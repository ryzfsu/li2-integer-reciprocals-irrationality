/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G024.Coordinates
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
def q11EdgeS003G024082P05U : Rat := ((3769694432364757642213 : Rat) / 2557360093284473622500)
def q11EdgeS003G024082P05LogArgument : Rat := ((14962601276384622639273261653584786919537369 : Rat) / 6540090646723971628466219026898272506250000)
def q11EdgeS003G024082P05AtanArgument : Rat := ((289976494797289049401 : Rat) / 66706331725000000000)
theorem q11EdgeS003G024082P05U_exact : q11EdgeS003G024082X - pinnedEdge 5 = q11EdgeS003G024082P05U := by
  have hBridge1 : q11EdgeS003G024082X = N3.frac (12014769027977344123801) (5114720186568947245000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2557360093284473622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12014769027977344123801 : Int) * 32 - (28 : Int) * 5114720186568947245000) * (2557360093284473622500 : Int) = (3769694432364757642213 : Int) * 5114720186568947245000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G024082X - pinnedEdge 5) = N3.frac (3769694432364757642213) (2557360093284473622500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G024082P05U = N3.frac (3769694432364757642213) (2557360093284473622500) := rfl
  have hInt9 : (2557360093284473622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2557360093284473622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3769694432364757642213 : Int) * 2557360093284473622500 = (3769694432364757642213 : Int) * 2557360093284473622500 := rfl
  have hBridge12 : (q11EdgeS003G024082X - pinnedEdge 5) = q11EdgeS003G024082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G024082P05LogArgument_exact : q11EdgeS003G024082P05U ^ 2 + q11EdgeS003G024082Y ^ 2 = q11EdgeS003G024082P05LogArgument := by
  have hBridge1 : q11EdgeS003G024082P05U = N3.frac (3769694432364757642213) (2557360093284473622500) := rfl
  have hInt2 : (2557360093284473622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2557360093284473622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6540090646723971628466219026898272506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3769694432364757642213 : Int) * (3769694432364757642213 : Int) * (6540090646723971628466219026898272506250000 : Int) = (14210596113401852329892636653584786919537369 : Int) * 2557360093284473622500 * 2557360093284473622500 := rfl
  have hBridge6 : (q11EdgeS003G024082P05U * q11EdgeS003G024082P05U) = N3.frac (14210596113401852329892636653584786919537369) (6540090646723971628466219026898272506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P05U ^ 2) = (q11EdgeS003G024082P05U * q11EdgeS003G024082P05U) := pow_two q11EdgeS003G024082P05U
  have hBridge8 : (q11EdgeS003G024082P05U ^ 2) = N3.frac (14210596113401852329892636653584786919537369) (6540090646723971628466219026898272506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082Y = N3.frac (346872924970000000) (1022944037313789449) := rfl
  have hInt10 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1046414503475835460554595044303723601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (346872924970000000 : Int) * (346872924970000000 : Int) * (1046414503475835460554595044303723601 : Int) = (120320826077243249500900000000000000 : Int) * 1022944037313789449 * 1022944037313789449 := rfl
  have hBridge14 : (q11EdgeS003G024082Y * q11EdgeS003G024082Y) = N3.frac (120320826077243249500900000000000000) (1046414503475835460554595044303723601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G024082Y ^ 2) = (q11EdgeS003G024082Y * q11EdgeS003G024082Y) := pow_two q11EdgeS003G024082Y
  have hBridge16 : (q11EdgeS003G024082Y ^ 2) = N3.frac (120320826077243249500900000000000000) (1046414503475835460554595044303723601) := hBridge15.trans hBridge14
  have hInt17 : (6540090646723971628466219026898272506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1046414503475835460554595044303723601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6540090646723971628466219026898272506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((14210596113401852329892636653584786919537369 : Int) * 1046414503475835460554595044303723601 + (120320826077243249500900000000000000 : Int) * 6540090646723971628466219026898272506250000) * (6540090646723971628466219026898272506250000 : Int) = (14962601276384622639273261653584786919537369 : Int) * 6540090646723971628466219026898272506250000 * 1046414503475835460554595044303723601 := rfl
  have hBridge21 : ((q11EdgeS003G024082P05U ^ 2) + (q11EdgeS003G024082Y ^ 2)) = N3.frac (14962601276384622639273261653584786919537369) (6540090646723971628466219026898272506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G024082P05LogArgument = N3.frac (14962601276384622639273261653584786919537369) (6540090646723971628466219026898272506250000) := rfl
  have hInt23 : (6540090646723971628466219026898272506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6540090646723971628466219026898272506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14962601276384622639273261653584786919537369 : Int) * 6540090646723971628466219026898272506250000 = (14962601276384622639273261653584786919537369 : Int) * 6540090646723971628466219026898272506250000 := rfl
  have hBridge26 : ((q11EdgeS003G024082P05U ^ 2) + (q11EdgeS003G024082Y ^ 2)) = q11EdgeS003G024082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G024082P05AtanArgument_exact : q11EdgeS003G024082P05U / q11EdgeS003G024082Y = q11EdgeS003G024082P05AtanArgument := by
  have hBridge1 : q11EdgeS003G024082P05U = N3.frac (3769694432364757642213) (2557360093284473622500) := rfl
  have hBridge2 : q11EdgeS003G024082Y = N3.frac (346872924970000000) (1022944037313789449) := rfl
  have hInt3 : (2557360093284473622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (66706331725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (346872924970000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3769694432364757642213 : Int) * 1022944037313789449 * (66706331725000000000 : Int) = (289976494797289049401 : Int) * 2557360093284473622500 * (346872924970000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G024082P05U / q11EdgeS003G024082Y) = N3.frac (289976494797289049401) (66706331725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G024082P05AtanArgument = N3.frac (289976494797289049401) (66706331725000000000) := rfl
  have hInt10 : (66706331725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (66706331725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (289976494797289049401 : Int) * 66706331725000000000 = (289976494797289049401 : Int) * 66706331725000000000 := rfl
  have hBridge13 : (q11EdgeS003G024082P05U / q11EdgeS003G024082Y) = q11EdgeS003G024082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G024082P05LogK : Int := 1
def q11EdgeS003G024082P05LogDown : Rat := ((1257746640973 : Rat) / 1099511627776)
def q11EdgeS003G024082P05LogUp : Rat := ((628873320487 : Rat) / 549755813888)
def q11EdgeS003G024082P05LogY : Rat := ((158235013197 : Rat) / 2357258268749)
theorem q11EdgeS003G024082P05LogK_exact : logRed q11EdgeS003G024082P05LogArgument = q11EdgeS003G024082P05LogK := by
  have hBridge1 : q11EdgeS003G024082P05LogArgument = N3.frac (14962601276384622639273261653584786919537369) (6540090646723971628466219026898272506250000) := rfl
  have hInt2 : (6540090646723971628466219026898272506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-526855471439134888634579399050605096667271 : Int) * 14962601276384622639273261653584786919537369 + (1205354600608509555186761932495389362737847 : Int) * 6540090646723971628466219026898272506250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G024082P05LogArgument.num = (14962601276384622639273261653584786919537369 : Int) ∧ q11EdgeS003G024082P05LogArgument.den = (6540090646723971628466219026898272506250000 : Nat) := N3.canonical hInt2 (-526855471439134888634579399050605096667271) (1205354600608509555186761932495389362737847) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14962601276384622639273261653584786919537369 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14962601276384622639273261653584786919537369 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14962601276384622639273261653584786919537369 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6540090646723971628466219026898272506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6540090646723971628466219026898272506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6540090646723971628466219026898272506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6540090646723971628466219026898272506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (13080181293447943256932438053796545012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14962601276384622639273261653584786919537369 : Int) * 1 * (13080181293447943256932438053796545012500000 : Int) = (14962601276384622639273261653584786919537369 : Int) * 6540090646723971628466219026898272506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G024082P05LogArgument / pow2z (1 : Int)) = N3.frac (14962601276384622639273261653584786919537369) (13080181293447943256932438053796545012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (13080181293447943256932438053796545012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13080181293447943256932438053796545012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14962601276384622639273261653584786919537369 : Int) * 3 ≤ (4 : Int) * 13080181293447943256932438053796545012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7432921344637905109909967254431819291387893 rfl
  have hBridge42 : (q11EdgeS003G024082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (13080181293447943256932438053796545012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13080181293447943256932438053796545012499999 rfl
  have hInt45 : (2 : Int) * 13080181293447943256932438053796545012500000 ≤ (14962601276384622639273261653584786919537369 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18727441242257981403954908853161270733612107 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G024082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G024082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G024082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14962601276384622639273261653584786919537369 : Int) - (Nat.log2 6540090646723971628466219026898272506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G024082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G024082P05LogDown_exact : rdn (q11EdgeS003G024082P05LogArgument / pow2z q11EdgeS003G024082P05LogK) = q11EdgeS003G024082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G024082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G024082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G024082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P05LogArgument = N3.frac (14962601276384622639273261653584786919537369) (6540090646723971628466219026898272506250000) := rfl
  have hInt10 : (6540090646723971628466219026898272506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13080181293447943256932438053796545012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14962601276384622639273261653584786919537369 : Int) * 1 * (13080181293447943256932438053796545012500000 : Int) = (14962601276384622639273261653584786919537369 : Int) * 6540090646723971628466219026898272506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P05LogArgument / pow2z q11EdgeS003G024082P05LogK) = N3.frac (14962601276384622639273261653584786919537369) (13080181293447943256932438053796545012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (13080181293447943256932438053796545012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1257746640973 : Int) * 13080181293447943256932438053796545012500000 ≤ (14962601276384622639273261653584786919537369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8890661520565728239764532105974028887861344 rfl
  have hInt18 : (14962601276384622639273261653584786919537369 : Int) * 1099511627776 < ((1257746640973 : Int)+1) * 13080181293447943256932438053796545012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4189519772882215017167905947822516124638655 rfl
  have hBridge19 : (rdn (q11EdgeS003G024082P05LogArgument / pow2z q11EdgeS003G024082P05LogK)) = N3.frac (1257746640973) 1099511627776 := root129_rdn_cert (1257746640973 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G024082P05LogDown = N3.frac (1257746640973) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1257746640973 : Int) * 1099511627776 = (1257746640973 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G024082P05LogArgument / pow2z q11EdgeS003G024082P05LogK)) = q11EdgeS003G024082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G024082P05LogUp_exact : rup (q11EdgeS003G024082P05LogArgument / pow2z q11EdgeS003G024082P05LogK) = q11EdgeS003G024082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G024082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G024082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G024082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P05LogArgument = N3.frac (14962601276384622639273261653584786919537369) (6540090646723971628466219026898272506250000) := rfl
  have hInt10 : (6540090646723971628466219026898272506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13080181293447943256932438053796545012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14962601276384622639273261653584786919537369 : Int) * 1 * (13080181293447943256932438053796545012500000 : Int) = (14962601276384622639273261653584786919537369 : Int) * 6540090646723971628466219026898272506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P05LogArgument / pow2z q11EdgeS003G024082P05LogK) = N3.frac (14962601276384622639273261653584786919537369) (13080181293447943256932438053796545012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (13080181293447943256932438053796545012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1257746640974 : Int)-1) * 13080181293447943256932438053796545012500000 < (14962601276384622639273261653584786919537369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8890661520565728239764532105974028887861343 rfl
  have hInt18 : (14962601276384622639273261653584786919537369 : Int) * 1099511627776 ≤ (1257746640974 : Int) * 13080181293447943256932438053796545012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4189519772882215017167905947822516124638656 rfl
  have hBridge19 : (rup (q11EdgeS003G024082P05LogArgument / pow2z q11EdgeS003G024082P05LogK)) = N3.frac (1257746640974) 1099511627776 := root129_rup_cert (1257746640974 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G024082P05LogUp = N3.frac (628873320487) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1257746640974 : Int) * 549755813888 = (628873320487 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G024082P05LogArgument / pow2z q11EdgeS003G024082P05LogK)) = q11EdgeS003G024082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G024082P05LogY_exact : logCoordinate q11EdgeS003G024082P05LogDown = q11EdgeS003G024082P05LogY := by
  have hBridge1 : q11EdgeS003G024082P05LogDown = N3.frac (1257746640973) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1257746640973 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (158235013197 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G024082P05LogDown - (1 : Rat)) = N3.frac (158235013197) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1257746640973 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2357258268749 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G024082P05LogDown + (1 : Rat)) = N3.frac (2357258268749) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2357258268749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2357258268749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (158235013197 : Int) * 1099511627776 * (2357258268749 : Int) = (158235013197 : Int) * 1099511627776 * (2357258268749 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G024082P05LogDown - (1 : Rat)) / (q11EdgeS003G024082P05LogDown + (1 : Rat))) = N3.frac (158235013197) (2357258268749) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G024082P05LogDown = ((q11EdgeS003G024082P05LogDown - (1 : Rat)) / (q11EdgeS003G024082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G024082P05LogDown = N3.frac (158235013197) (2357258268749) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G024082P05LogY = N3.frac (158235013197) (2357258268749) := rfl
  have hInt23 : (2357258268749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2357258268749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (158235013197 : Int) * 2357258268749 = (158235013197 : Int) * 2357258268749 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G024082P05LogDown = q11EdgeS003G024082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G024082P05LogH0 : Rat := ((2042612544476472411662348410907411201907129195928474731358000639314939926981161378554094657836489519307224033437218638109779052 : Rat) / 2039540847657338784474367572951142547691117978533603871861978551155198973706388064417863597289880355382155368034609123048125385)
def q11EdgeS003G024082P05LogH1 : Rat := ((368039496167840677643697522046148797625225347691066404522459882649370250894122018271676190855111761089 : Rat) / 1101131855362623281915465107033600200202468943757497038658725004262406701744081147166921242951565501155)
def q11EdgeS003G024082P05LogH2 : Rat := ((13253610254178921186945281894835792480942518487383522559872123053139681843552 : Rat) / 66054701821029266999979943379613761072019005790627330559072638059126953875385)
def q11EdgeS003G024082P05LogH3 : Rat := ((340836693461052357352820635886515051591239068258855 : Rat) / 2377493818609868194154462150922108016805585468850077)
def q11EdgeS003G024082P05LogH4 : Rat := ((61348676876053952687722292 : Rat) / 550109988012967738292475099)
def q11EdgeS003G024082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G024082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G024082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G024082P05LogP1 : Rat := ((25038319401454764160809 : Rat) / 5556666545585532710025001)
def q11EdgeS003G024082P05LogP2 : Rat := ((626917438449266059422133747552774314011534481 : Rat) / 30876543098829457066941066895092311906566045050001)
def q11EdgeS003G024082P05LogP3 : Rat := ((15696959062234581312632938650002538359075465601753992009598332355129 : Rat) / 171570654080595498701246606180814963823425989066564494958630228725005075001)
def q11EdgeS003G024082P05LogP4 : Rat := ((393025474631789298108399691166940296910705920522089903786607503599383139644375112251939361 : Rat) / 953360913733872971355381045050736104071401682906923842994567103257494979865005322222442634590100001)
def q11EdgeS003G024082P05LogP5 : Rat := ((9840697366739097214319201166835983082615516788462610160200454087586980309777485534049724009022301138687920703049 : Rat) / 5297508695213866972660694994678292331665241502684685381459684548455062269367241725760684668285403520473130826063919800125001)
def q11EdgeS003G024082P05LogP6 : Rat := ((246394523801468346366273951235931374139251299276514751346353797313016118919668832924564415820212841576715242545402833935516215772606641 : Rat) / 29436489341643360849753696086348374575995197720007638599462991206365768616708622913659737217262105169700614886775573333102774212363819233205635150001)
theorem q11EdgeS003G024082P05LogH6_exact : hsum (q11EdgeS003G024082P05LogY ^ 2) 6 0 = q11EdgeS003G024082P05LogH6 := by
  have hBridge1 : q11EdgeS003G024082P05LogY = N3.frac (158235013197) (2357258268749) := rfl
  have hInt2 : (2357258268749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2357258268749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5556666545585532710025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (158235013197 : Int) * (158235013197 : Int) * (5556666545585532710025001 : Int) = (25038319401454764160809 : Int) * 2357258268749 * 2357258268749 := rfl
  have hBridge6 : (q11EdgeS003G024082P05LogY * q11EdgeS003G024082P05LogY) = N3.frac (25038319401454764160809) (5556666545585532710025001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P05LogY ^ 2) = (q11EdgeS003G024082P05LogY * q11EdgeS003G024082P05LogY) := pow_two q11EdgeS003G024082P05LogY
  have hBridge8 : (q11EdgeS003G024082P05LogY ^ 2) = N3.frac (25038319401454764160809) (5556666545585532710025001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G024082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G024082P05LogH5_exact : hsum (q11EdgeS003G024082P05LogY ^ 2) 5 1 = q11EdgeS003G024082P05LogH5 := by
  have hBridge1 : q11EdgeS003G024082P05LogY = N3.frac (158235013197) (2357258268749) := rfl
  have hInt2 : (2357258268749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2357258268749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5556666545585532710025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (158235013197 : Int) * (158235013197 : Int) * (5556666545585532710025001 : Int) = (25038319401454764160809 : Int) * 2357258268749 * 2357258268749 := rfl
  have hBridge6 : (q11EdgeS003G024082P05LogY * q11EdgeS003G024082P05LogY) = N3.frac (25038319401454764160809) (5556666545585532710025001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P05LogY ^ 2) = (q11EdgeS003G024082P05LogY * q11EdgeS003G024082P05LogY) := pow_two q11EdgeS003G024082P05LogY
  have hBridge8 : (q11EdgeS003G024082P05LogY ^ 2) = N3.frac (25038319401454764160809) (5556666545585532710025001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5556666545585532710025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25038319401454764160809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5556666545585532710025001 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G024082P05LogY ^ 2) * q11EdgeS003G024082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G024082P05LogY ^ 2) * q11EdgeS003G024082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G024082P05LogY ^ 2) * q11EdgeS003G024082P05LogH6)) = q11EdgeS003G024082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082P05LogY ^ 2) 5 0 q11EdgeS003G024082P05LogH6 q11EdgeS003G024082P05LogH5 q11EdgeS003G024082P05LogH6_exact hBridge32
theorem q11EdgeS003G024082P05LogH4_exact : hsum (q11EdgeS003G024082P05LogY ^ 2) 4 2 = q11EdgeS003G024082P05LogH4 := by
  have hBridge1 : q11EdgeS003G024082P05LogY = N3.frac (158235013197) (2357258268749) := rfl
  have hInt2 : (2357258268749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2357258268749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5556666545585532710025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (158235013197 : Int) * (158235013197 : Int) * (5556666545585532710025001 : Int) = (25038319401454764160809 : Int) * 2357258268749 * 2357258268749 := rfl
  have hBridge6 : (q11EdgeS003G024082P05LogY * q11EdgeS003G024082P05LogY) = N3.frac (25038319401454764160809) (5556666545585532710025001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P05LogY ^ 2) = (q11EdgeS003G024082P05LogY * q11EdgeS003G024082P05LogY) := pow_two q11EdgeS003G024082P05LogY
  have hBridge8 : (q11EdgeS003G024082P05LogY ^ 2) = N3.frac (25038319401454764160809) (5556666545585532710025001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P05LogH4 = N3.frac (61348676876053952687722292) (550109988012967738292475099) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5556666545585532710025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61123332001440859810275011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25038319401454764160809 : Int) * (1 : Int) * (61123332001440859810275011 : Int) = (25038319401454764160809 : Int) * 5556666545585532710025001 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G024082P05LogY ^ 2) * q11EdgeS003G024082P05LogH5) = N3.frac (25038319401454764160809) (61123332001440859810275011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61123332001440859810275011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (550109988012967738292475099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61123332001440859810275011 + (25038319401454764160809 : Int) * 9) * (550109988012967738292475099 : Int) = (61348676876053952687722292 : Int) * 9 * 61123332001440859810275011 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G024082P05LogY ^ 2) * q11EdgeS003G024082P05LogH5)) = N3.frac (61348676876053952687722292) (550109988012967738292475099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (550109988012967738292475099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (550109988012967738292475099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (61348676876053952687722292 : Int) * 550109988012967738292475099 = (61348676876053952687722292 : Int) * 550109988012967738292475099 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G024082P05LogY ^ 2) * q11EdgeS003G024082P05LogH5)) = q11EdgeS003G024082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082P05LogY ^ 2) 4 1 q11EdgeS003G024082P05LogH5 q11EdgeS003G024082P05LogH4 q11EdgeS003G024082P05LogH5_exact hBridge32
theorem q11EdgeS003G024082P05LogH3_exact : hsum (q11EdgeS003G024082P05LogY ^ 2) 3 3 = q11EdgeS003G024082P05LogH3 := by
  have hBridge1 : q11EdgeS003G024082P05LogY = N3.frac (158235013197) (2357258268749) := rfl
  have hInt2 : (2357258268749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2357258268749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5556666545585532710025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (158235013197 : Int) * (158235013197 : Int) * (5556666545585532710025001 : Int) = (25038319401454764160809 : Int) * 2357258268749 * 2357258268749 := rfl
  have hBridge6 : (q11EdgeS003G024082P05LogY * q11EdgeS003G024082P05LogY) = N3.frac (25038319401454764160809) (5556666545585532710025001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P05LogY ^ 2) = (q11EdgeS003G024082P05LogY * q11EdgeS003G024082P05LogY) := pow_two q11EdgeS003G024082P05LogY
  have hBridge8 : (q11EdgeS003G024082P05LogY ^ 2) = N3.frac (25038319401454764160809) (5556666545585532710025001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P05LogH3 = N3.frac (340836693461052357352820635886515051591239068258855) (2377493818609868194154462150922108016805585468850077) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082P05LogH4 = N3.frac (61348676876053952687722292) (550109988012967738292475099) := rfl
  have hInt19 : (5556666545585532710025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (550109988012967738292475099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (339641974087124027736351735846015430972226495550011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25038319401454764160809 : Int) * (61348676876053952687722292 : Int) * (339641974087124027736351735846015430972226495550011 : Int) = (170674196275475659495557148642802945573224672692 : Int) * 5556666545585532710025001 * 550109988012967738292475099 := rfl
  have hBridge23 : ((q11EdgeS003G024082P05LogY ^ 2) * q11EdgeS003G024082P05LogH4) = N3.frac (170674196275475659495557148642802945573224672692) (339641974087124027736351735846015430972226495550011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (339641974087124027736351735846015430972226495550011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2377493818609868194154462150922108016805585468850077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 339641974087124027736351735846015430972226495550011 + (170674196275475659495557148642802945573224672692 : Int) * 7) * (2377493818609868194154462150922108016805585468850077 : Int) = (340836693461052357352820635886515051591239068258855 : Int) * 7 * 339641974087124027736351735846015430972226495550011 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G024082P05LogY ^ 2) * q11EdgeS003G024082P05LogH4)) = N3.frac (340836693461052357352820635886515051591239068258855) (2377493818609868194154462150922108016805585468850077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2377493818609868194154462150922108016805585468850077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2377493818609868194154462150922108016805585468850077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (340836693461052357352820635886515051591239068258855 : Int) * 2377493818609868194154462150922108016805585468850077 = (340836693461052357352820635886515051591239068258855 : Int) * 2377493818609868194154462150922108016805585468850077 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G024082P05LogY ^ 2) * q11EdgeS003G024082P05LogH4)) = q11EdgeS003G024082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082P05LogY ^ 2) 3 2 q11EdgeS003G024082P05LogH4 q11EdgeS003G024082P05LogH3 q11EdgeS003G024082P05LogH4_exact hBridge32
theorem q11EdgeS003G024082P05LogH2_exact : hsum (q11EdgeS003G024082P05LogY ^ 2) 2 4 = q11EdgeS003G024082P05LogH2 := by
  have hBridge1 : q11EdgeS003G024082P05LogY = N3.frac (158235013197) (2357258268749) := rfl
  have hInt2 : (2357258268749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2357258268749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5556666545585532710025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (158235013197 : Int) * (158235013197 : Int) * (5556666545585532710025001 : Int) = (25038319401454764160809 : Int) * 2357258268749 * 2357258268749 := rfl
  have hBridge6 : (q11EdgeS003G024082P05LogY * q11EdgeS003G024082P05LogY) = N3.frac (25038319401454764160809) (5556666545585532710025001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P05LogY ^ 2) = (q11EdgeS003G024082P05LogY * q11EdgeS003G024082P05LogY) := pow_two q11EdgeS003G024082P05LogY
  have hBridge8 : (q11EdgeS003G024082P05LogY ^ 2) = N3.frac (25038319401454764160809) (5556666545585532710025001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P05LogH2 = N3.frac (13253610254178921186945281894835792480942518487383522559872123053139681843552) (66054701821029266999979943379613761072019005790627330559072638059126953875385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082P05LogH3 = N3.frac (340836693461052357352820635886515051591239068258855) (2377493818609868194154462150922108016805585468850077) := rfl
  have hInt19 : (5556666545585532710025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2377493818609868194154462150922108016805585468850077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13210940364205853399995988675922752214403801158125466111814527611825390775077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25038319401454764160809 : Int) * (340836693461052357352820635886515051591239068258855 : Int) * (13210940364205853399995988675922752214403801158125466111814527611825390775077 : Int) = (8533977994613557389858643782608053307743465851611289611519088262858213695 : Int) * 5556666545585532710025001 * 2377493818609868194154462150922108016805585468850077 := rfl
  have hBridge23 : ((q11EdgeS003G024082P05LogY ^ 2) * q11EdgeS003G024082P05LogH3) = N3.frac (8533977994613557389858643782608053307743465851611289611519088262858213695) (13210940364205853399995988675922752214403801158125466111814527611825390775077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13210940364205853399995988675922752214403801158125466111814527611825390775077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (66054701821029266999979943379613761072019005790627330559072638059126953875385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13210940364205853399995988675922752214403801158125466111814527611825390775077 + (8533977994613557389858643782608053307743465851611289611519088262858213695 : Int) * 5) * (66054701821029266999979943379613761072019005790627330559072638059126953875385 : Int) = (13253610254178921186945281894835792480942518487383522559872123053139681843552 : Int) * 5 * 13210940364205853399995988675922752214403801158125466111814527611825390775077 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G024082P05LogY ^ 2) * q11EdgeS003G024082P05LogH3)) = N3.frac (13253610254178921186945281894835792480942518487383522559872123053139681843552) (66054701821029266999979943379613761072019005790627330559072638059126953875385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (66054701821029266999979943379613761072019005790627330559072638059126953875385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (66054701821029266999979943379613761072019005790627330559072638059126953875385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13253610254178921186945281894835792480942518487383522559872123053139681843552 : Int) * 66054701821029266999979943379613761072019005790627330559072638059126953875385 = (13253610254178921186945281894835792480942518487383522559872123053139681843552 : Int) * 66054701821029266999979943379613761072019005790627330559072638059126953875385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G024082P05LogY ^ 2) * q11EdgeS003G024082P05LogH3)) = q11EdgeS003G024082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082P05LogY ^ 2) 2 3 q11EdgeS003G024082P05LogH3 q11EdgeS003G024082P05LogH2 q11EdgeS003G024082P05LogH3_exact hBridge32
theorem q11EdgeS003G024082P05LogH1_exact : hsum (q11EdgeS003G024082P05LogY ^ 2) 1 5 = q11EdgeS003G024082P05LogH1 := by
  have hBridge1 : q11EdgeS003G024082P05LogY = N3.frac (158235013197) (2357258268749) := rfl
  have hInt2 : (2357258268749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2357258268749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5556666545585532710025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (158235013197 : Int) * (158235013197 : Int) * (5556666545585532710025001 : Int) = (25038319401454764160809 : Int) * 2357258268749 * 2357258268749 := rfl
  have hBridge6 : (q11EdgeS003G024082P05LogY * q11EdgeS003G024082P05LogY) = N3.frac (25038319401454764160809) (5556666545585532710025001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P05LogY ^ 2) = (q11EdgeS003G024082P05LogY * q11EdgeS003G024082P05LogY) := pow_two q11EdgeS003G024082P05LogY
  have hBridge8 : (q11EdgeS003G024082P05LogY ^ 2) = N3.frac (25038319401454764160809) (5556666545585532710025001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P05LogH1 = N3.frac (368039496167840677643697522046148797625225347691066404522459882649370250894122018271676190855111761089) (1101131855362623281915465107033600200202468943757497038658725004262406701744081147166921242951565501155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082P05LogH2 = N3.frac (13253610254178921186945281894835792480942518487383522559872123053139681843552) (66054701821029266999979943379613761072019005790627330559072638059126953875385) := rfl
  have hInt19 : (5556666545585532710025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (66054701821029266999979943379613761072019005790627330559072638059126953875385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (367043951787541093971821702344533400067489647919165679552908334754135567248027049055640414317188500385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25038319401454764160809 : Int) * (13253610254178921186945281894835792480942518487383522559872123053139681843552 : Int) * (367043951787541093971821702344533400067489647919165679552908334754135567248027049055640414317188500385 : Int) = (331848126766527890625273233871799185911899923966908323183849298411561215364989738678592179307753568 : Int) * 5556666545585532710025001 * 66054701821029266999979943379613761072019005790627330559072638059126953875385 := rfl
  have hBridge23 : ((q11EdgeS003G024082P05LogY ^ 2) * q11EdgeS003G024082P05LogH2) = N3.frac (331848126766527890625273233871799185911899923966908323183849298411561215364989738678592179307753568) (367043951787541093971821702344533400067489647919165679552908334754135567248027049055640414317188500385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (367043951787541093971821702344533400067489647919165679552908334754135567248027049055640414317188500385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1101131855362623281915465107033600200202468943757497038658725004262406701744081147166921242951565501155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 367043951787541093971821702344533400067489647919165679552908334754135567248027049055640414317188500385 + (331848126766527890625273233871799185911899923966908323183849298411561215364989738678592179307753568 : Int) * 3) * (1101131855362623281915465107033600200202468943757497038658725004262406701744081147166921242951565501155 : Int) = (368039496167840677643697522046148797625225347691066404522459882649370250894122018271676190855111761089 : Int) * 3 * 367043951787541093971821702344533400067489647919165679552908334754135567248027049055640414317188500385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G024082P05LogY ^ 2) * q11EdgeS003G024082P05LogH2)) = N3.frac (368039496167840677643697522046148797625225347691066404522459882649370250894122018271676190855111761089) (1101131855362623281915465107033600200202468943757497038658725004262406701744081147166921242951565501155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1101131855362623281915465107033600200202468943757497038658725004262406701744081147166921242951565501155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1101131855362623281915465107033600200202468943757497038658725004262406701744081147166921242951565501155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (368039496167840677643697522046148797625225347691066404522459882649370250894122018271676190855111761089 : Int) * 1101131855362623281915465107033600200202468943757497038658725004262406701744081147166921242951565501155 = (368039496167840677643697522046148797625225347691066404522459882649370250894122018271676190855111761089 : Int) * 1101131855362623281915465107033600200202468943757497038658725004262406701744081147166921242951565501155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G024082P05LogY ^ 2) * q11EdgeS003G024082P05LogH2)) = q11EdgeS003G024082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082P05LogY ^ 2) 1 4 q11EdgeS003G024082P05LogH2 q11EdgeS003G024082P05LogH1 q11EdgeS003G024082P05LogH2_exact hBridge32
theorem q11EdgeS003G024082P05LogH0_exact : hsum (q11EdgeS003G024082P05LogY ^ 2) 0 6 = q11EdgeS003G024082P05LogH0 := by
  have hBridge1 : q11EdgeS003G024082P05LogY = N3.frac (158235013197) (2357258268749) := rfl
  have hInt2 : (2357258268749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2357258268749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5556666545585532710025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (158235013197 : Int) * (158235013197 : Int) * (5556666545585532710025001 : Int) = (25038319401454764160809 : Int) * 2357258268749 * 2357258268749 := rfl
  have hBridge6 : (q11EdgeS003G024082P05LogY * q11EdgeS003G024082P05LogY) = N3.frac (25038319401454764160809) (5556666545585532710025001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P05LogY ^ 2) = (q11EdgeS003G024082P05LogY * q11EdgeS003G024082P05LogY) := pow_two q11EdgeS003G024082P05LogY
  have hBridge8 : (q11EdgeS003G024082P05LogY ^ 2) = N3.frac (25038319401454764160809) (5556666545585532710025001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P05LogH0 = N3.frac (2042612544476472411662348410907411201907129195928474731358000639314939926981161378554094657836489519307224033437218638109779052) (2039540847657338784474367572951142547691117978533603871861978551155198973706388064417863597289880355382155368034609123048125385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082P05LogH1 = N3.frac (368039496167840677643697522046148797625225347691066404522459882649370250894122018271676190855111761089) (1101131855362623281915465107033600200202468943757497038658725004262406701744081147166921242951565501155) := rfl
  have hInt19 : (5556666545585532710025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1101131855362623281915465107033600200202468943757497038658725004262406701744081147166921242951565501155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2039540847657338784474367572951142547691117978533603871861978551155198973706388064417863597289880355382155368034609123048125385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25038319401454764160809 : Int) * (368039496167840677643697522046148797625225347691066404522459882649370250894122018271676190855111761089 : Int) * (2039540847657338784474367572951142547691117978533603871861978551155198973706388064417863597289880355382155368034609123048125385 : Int) = (3071696819133627187980837956268654216011217394870859496022088159740953274773314136231060546609163925068665402609515061653667 : Int) * 5556666545585532710025001 * 1101131855362623281915465107033600200202468943757497038658725004262406701744081147166921242951565501155 := rfl
  have hBridge23 : ((q11EdgeS003G024082P05LogY ^ 2) * q11EdgeS003G024082P05LogH1) = N3.frac (3071696819133627187980837956268654216011217394870859496022088159740953274773314136231060546609163925068665402609515061653667) (2039540847657338784474367572951142547691117978533603871861978551155198973706388064417863597289880355382155368034609123048125385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2039540847657338784474367572951142547691117978533603871861978551155198973706388064417863597289880355382155368034609123048125385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2039540847657338784474367572951142547691117978533603871861978551155198973706388064417863597289880355382155368034609123048125385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2039540847657338784474367572951142547691117978533603871861978551155198973706388064417863597289880355382155368034609123048125385 + (3071696819133627187980837956268654216011217394870859496022088159740953274773314136231060546609163925068665402609515061653667 : Int) * 1) * (2039540847657338784474367572951142547691117978533603871861978551155198973706388064417863597289880355382155368034609123048125385 : Int) = (2042612544476472411662348410907411201907129195928474731358000639314939926981161378554094657836489519307224033437218638109779052 : Int) * 1 * 2039540847657338784474367572951142547691117978533603871861978551155198973706388064417863597289880355382155368034609123048125385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G024082P05LogY ^ 2) * q11EdgeS003G024082P05LogH1)) = N3.frac (2042612544476472411662348410907411201907129195928474731358000639314939926981161378554094657836489519307224033437218638109779052) (2039540847657338784474367572951142547691117978533603871861978551155198973706388064417863597289880355382155368034609123048125385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2039540847657338784474367572951142547691117978533603871861978551155198973706388064417863597289880355382155368034609123048125385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2039540847657338784474367572951142547691117978533603871861978551155198973706388064417863597289880355382155368034609123048125385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2042612544476472411662348410907411201907129195928474731358000639314939926981161378554094657836489519307224033437218638109779052 : Int) * 2039540847657338784474367572951142547691117978533603871861978551155198973706388064417863597289880355382155368034609123048125385 = (2042612544476472411662348410907411201907129195928474731358000639314939926981161378554094657836489519307224033437218638109779052 : Int) * 2039540847657338784474367572951142547691117978533603871861978551155198973706388064417863597289880355382155368034609123048125385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G024082P05LogY ^ 2) * q11EdgeS003G024082P05LogH1)) = q11EdgeS003G024082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082P05LogY ^ 2) 0 5 q11EdgeS003G024082P05LogH1 q11EdgeS003G024082P05LogH0 q11EdgeS003G024082P05LogH1_exact hBridge32
theorem q11EdgeS003G024082P05LogP0_exact : (q11EdgeS003G024082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G024082P05LogP0 := by
  have hBridge1 : q11EdgeS003G024082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G024082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G024082P05LogP1_exact : (q11EdgeS003G024082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G024082P05LogP1 := by
  have hBridge1 : q11EdgeS003G024082P05LogP1 = N3.frac (25038319401454764160809) (5556666545585532710025001) := rfl
  have hBridge2 : q11EdgeS003G024082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G024082P05LogY = N3.frac (158235013197) (2357258268749) := rfl
  have hInt4 : (2357258268749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2357258268749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5556666545585532710025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (158235013197 : Int) * (158235013197 : Int) * (5556666545585532710025001 : Int) = (25038319401454764160809 : Int) * 2357258268749 * 2357258268749 := rfl
  have hBridge8 : (q11EdgeS003G024082P05LogY * q11EdgeS003G024082P05LogY) = N3.frac (25038319401454764160809) (5556666545585532710025001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P05LogY ^ 2) = (q11EdgeS003G024082P05LogY * q11EdgeS003G024082P05LogY) := pow_two q11EdgeS003G024082P05LogY
  have hBridge10 : (q11EdgeS003G024082P05LogY ^ 2) = N3.frac (25038319401454764160809) (5556666545585532710025001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5556666545585532710025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5556666545585532710025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (25038319401454764160809 : Int) * (5556666545585532710025001 : Int) = (25038319401454764160809 : Int) * 1 * 5556666545585532710025001 := rfl
  have hBridge15 : (q11EdgeS003G024082P05LogP0 * (q11EdgeS003G024082P05LogY ^ 2)) = N3.frac (25038319401454764160809) (5556666545585532710025001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5556666545585532710025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5556666545585532710025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25038319401454764160809 : Int) * 5556666545585532710025001 = (25038319401454764160809 : Int) * 5556666545585532710025001 := rfl
  have hBridge19 : (q11EdgeS003G024082P05LogP0 * (q11EdgeS003G024082P05LogY ^ 2)) = q11EdgeS003G024082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P05LogY ^ 2) 0 q11EdgeS003G024082P05LogP0 q11EdgeS003G024082P05LogP1 q11EdgeS003G024082P05LogP0_exact hBridge19
theorem q11EdgeS003G024082P05LogP2_exact : (q11EdgeS003G024082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G024082P05LogP2 := by
  have hBridge1 : q11EdgeS003G024082P05LogP2 = N3.frac (626917438449266059422133747552774314011534481) (30876543098829457066941066895092311906566045050001) := rfl
  have hBridge2 : q11EdgeS003G024082P05LogP1 = N3.frac (25038319401454764160809) (5556666545585532710025001) := rfl
  have hBridge3 : q11EdgeS003G024082P05LogY = N3.frac (158235013197) (2357258268749) := rfl
  have hInt4 : (2357258268749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2357258268749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5556666545585532710025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (158235013197 : Int) * (158235013197 : Int) * (5556666545585532710025001 : Int) = (25038319401454764160809 : Int) * 2357258268749 * 2357258268749 := rfl
  have hBridge8 : (q11EdgeS003G024082P05LogY * q11EdgeS003G024082P05LogY) = N3.frac (25038319401454764160809) (5556666545585532710025001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P05LogY ^ 2) = (q11EdgeS003G024082P05LogY * q11EdgeS003G024082P05LogY) := pow_two q11EdgeS003G024082P05LogY
  have hBridge10 : (q11EdgeS003G024082P05LogY ^ 2) = N3.frac (25038319401454764160809) (5556666545585532710025001) := hBridge9.trans hBridge8
  have hInt11 : (5556666545585532710025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5556666545585532710025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (30876543098829457066941066895092311906566045050001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25038319401454764160809 : Int) * (25038319401454764160809 : Int) * (30876543098829457066941066895092311906566045050001 : Int) = (626917438449266059422133747552774314011534481 : Int) * 5556666545585532710025001 * 5556666545585532710025001 := rfl
  have hBridge15 : (q11EdgeS003G024082P05LogP1 * (q11EdgeS003G024082P05LogY ^ 2)) = N3.frac (626917438449266059422133747552774314011534481) (30876543098829457066941066895092311906566045050001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (30876543098829457066941066895092311906566045050001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (30876543098829457066941066895092311906566045050001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (626917438449266059422133747552774314011534481 : Int) * 30876543098829457066941066895092311906566045050001 = (626917438449266059422133747552774314011534481 : Int) * 30876543098829457066941066895092311906566045050001 := rfl
  have hBridge19 : (q11EdgeS003G024082P05LogP1 * (q11EdgeS003G024082P05LogY ^ 2)) = q11EdgeS003G024082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P05LogY ^ 2) 1 q11EdgeS003G024082P05LogP1 q11EdgeS003G024082P05LogP2 q11EdgeS003G024082P05LogP1_exact hBridge19
theorem q11EdgeS003G024082P05LogP3_exact : (q11EdgeS003G024082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G024082P05LogP3 := by
  have hBridge1 : q11EdgeS003G024082P05LogP3 = N3.frac (15696959062234581312632938650002538359075465601753992009598332355129) (171570654080595498701246606180814963823425989066564494958630228725005075001) := rfl
  have hBridge2 : q11EdgeS003G024082P05LogP2 = N3.frac (626917438449266059422133747552774314011534481) (30876543098829457066941066895092311906566045050001) := rfl
  have hBridge3 : q11EdgeS003G024082P05LogY = N3.frac (158235013197) (2357258268749) := rfl
  have hInt4 : (2357258268749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2357258268749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5556666545585532710025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (158235013197 : Int) * (158235013197 : Int) * (5556666545585532710025001 : Int) = (25038319401454764160809 : Int) * 2357258268749 * 2357258268749 := rfl
  have hBridge8 : (q11EdgeS003G024082P05LogY * q11EdgeS003G024082P05LogY) = N3.frac (25038319401454764160809) (5556666545585532710025001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P05LogY ^ 2) = (q11EdgeS003G024082P05LogY * q11EdgeS003G024082P05LogY) := pow_two q11EdgeS003G024082P05LogY
  have hBridge10 : (q11EdgeS003G024082P05LogY ^ 2) = N3.frac (25038319401454764160809) (5556666545585532710025001) := hBridge9.trans hBridge8
  have hInt11 : (30876543098829457066941066895092311906566045050001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5556666545585532710025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (171570654080595498701246606180814963823425989066564494958630228725005075001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (626917438449266059422133747552774314011534481 : Int) * (25038319401454764160809 : Int) * (171570654080595498701246606180814963823425989066564494958630228725005075001 : Int) = (15696959062234581312632938650002538359075465601753992009598332355129 : Int) * 30876543098829457066941066895092311906566045050001 * 5556666545585532710025001 := rfl
  have hBridge15 : (q11EdgeS003G024082P05LogP2 * (q11EdgeS003G024082P05LogY ^ 2)) = N3.frac (15696959062234581312632938650002538359075465601753992009598332355129) (171570654080595498701246606180814963823425989066564494958630228725005075001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (171570654080595498701246606180814963823425989066564494958630228725005075001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (171570654080595498701246606180814963823425989066564494958630228725005075001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15696959062234581312632938650002538359075465601753992009598332355129 : Int) * 171570654080595498701246606180814963823425989066564494958630228725005075001 = (15696959062234581312632938650002538359075465601753992009598332355129 : Int) * 171570654080595498701246606180814963823425989066564494958630228725005075001 := rfl
  have hBridge19 : (q11EdgeS003G024082P05LogP2 * (q11EdgeS003G024082P05LogY ^ 2)) = q11EdgeS003G024082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P05LogY ^ 2) 2 q11EdgeS003G024082P05LogP2 q11EdgeS003G024082P05LogP3 q11EdgeS003G024082P05LogP2_exact hBridge19
theorem q11EdgeS003G024082P05LogP4_exact : (q11EdgeS003G024082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G024082P05LogP4 := by
  have hBridge1 : q11EdgeS003G024082P05LogP4 = N3.frac (393025474631789298108399691166940296910705920522089903786607503599383139644375112251939361) (953360913733872971355381045050736104071401682906923842994567103257494979865005322222442634590100001) := rfl
  have hBridge2 : q11EdgeS003G024082P05LogP3 = N3.frac (15696959062234581312632938650002538359075465601753992009598332355129) (171570654080595498701246606180814963823425989066564494958630228725005075001) := rfl
  have hBridge3 : q11EdgeS003G024082P05LogY = N3.frac (158235013197) (2357258268749) := rfl
  have hInt4 : (2357258268749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2357258268749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5556666545585532710025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (158235013197 : Int) * (158235013197 : Int) * (5556666545585532710025001 : Int) = (25038319401454764160809 : Int) * 2357258268749 * 2357258268749 := rfl
  have hBridge8 : (q11EdgeS003G024082P05LogY * q11EdgeS003G024082P05LogY) = N3.frac (25038319401454764160809) (5556666545585532710025001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P05LogY ^ 2) = (q11EdgeS003G024082P05LogY * q11EdgeS003G024082P05LogY) := pow_two q11EdgeS003G024082P05LogY
  have hBridge10 : (q11EdgeS003G024082P05LogY ^ 2) = N3.frac (25038319401454764160809) (5556666545585532710025001) := hBridge9.trans hBridge8
  have hInt11 : (171570654080595498701246606180814963823425989066564494958630228725005075001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5556666545585532710025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (953360913733872971355381045050736104071401682906923842994567103257494979865005322222442634590100001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15696959062234581312632938650002538359075465601753992009598332355129 : Int) * (25038319401454764160809 : Int) * (953360913733872971355381045050736104071401682906923842994567103257494979865005322222442634590100001 : Int) = (393025474631789298108399691166940296910705920522089903786607503599383139644375112251939361 : Int) * 171570654080595498701246606180814963823425989066564494958630228725005075001 * 5556666545585532710025001 := rfl
  have hBridge15 : (q11EdgeS003G024082P05LogP3 * (q11EdgeS003G024082P05LogY ^ 2)) = N3.frac (393025474631789298108399691166940296910705920522089903786607503599383139644375112251939361) (953360913733872971355381045050736104071401682906923842994567103257494979865005322222442634590100001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (953360913733872971355381045050736104071401682906923842994567103257494979865005322222442634590100001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (953360913733872971355381045050736104071401682906923842994567103257494979865005322222442634590100001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (393025474631789298108399691166940296910705920522089903786607503599383139644375112251939361 : Int) * 953360913733872971355381045050736104071401682906923842994567103257494979865005322222442634590100001 = (393025474631789298108399691166940296910705920522089903786607503599383139644375112251939361 : Int) * 953360913733872971355381045050736104071401682906923842994567103257494979865005322222442634590100001 := rfl
  have hBridge19 : (q11EdgeS003G024082P05LogP3 * (q11EdgeS003G024082P05LogY ^ 2)) = q11EdgeS003G024082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P05LogY ^ 2) 3 q11EdgeS003G024082P05LogP3 q11EdgeS003G024082P05LogP4 q11EdgeS003G024082P05LogP3_exact hBridge19
theorem q11EdgeS003G024082P05LogP5_exact : (q11EdgeS003G024082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G024082P05LogP5 := by
  have hBridge1 : q11EdgeS003G024082P05LogP5 = N3.frac (9840697366739097214319201166835983082615516788462610160200454087586980309777485534049724009022301138687920703049) (5297508695213866972660694994678292331665241502684685381459684548455062269367241725760684668285403520473130826063919800125001) := rfl
  have hBridge2 : q11EdgeS003G024082P05LogP4 = N3.frac (393025474631789298108399691166940296910705920522089903786607503599383139644375112251939361) (953360913733872971355381045050736104071401682906923842994567103257494979865005322222442634590100001) := rfl
  have hBridge3 : q11EdgeS003G024082P05LogY = N3.frac (158235013197) (2357258268749) := rfl
  have hInt4 : (2357258268749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2357258268749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5556666545585532710025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (158235013197 : Int) * (158235013197 : Int) * (5556666545585532710025001 : Int) = (25038319401454764160809 : Int) * 2357258268749 * 2357258268749 := rfl
  have hBridge8 : (q11EdgeS003G024082P05LogY * q11EdgeS003G024082P05LogY) = N3.frac (25038319401454764160809) (5556666545585532710025001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P05LogY ^ 2) = (q11EdgeS003G024082P05LogY * q11EdgeS003G024082P05LogY) := pow_two q11EdgeS003G024082P05LogY
  have hBridge10 : (q11EdgeS003G024082P05LogY ^ 2) = N3.frac (25038319401454764160809) (5556666545585532710025001) := hBridge9.trans hBridge8
  have hInt11 : (953360913733872971355381045050736104071401682906923842994567103257494979865005322222442634590100001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5556666545585532710025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5297508695213866972660694994678292331665241502684685381459684548455062269367241725760684668285403520473130826063919800125001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (393025474631789298108399691166940296910705920522089903786607503599383139644375112251939361 : Int) * (25038319401454764160809 : Int) * (5297508695213866972660694994678292331665241502684685381459684548455062269367241725760684668285403520473130826063919800125001 : Int) = (9840697366739097214319201166835983082615516788462610160200454087586980309777485534049724009022301138687920703049 : Int) * 953360913733872971355381045050736104071401682906923842994567103257494979865005322222442634590100001 * 5556666545585532710025001 := rfl
  have hBridge15 : (q11EdgeS003G024082P05LogP4 * (q11EdgeS003G024082P05LogY ^ 2)) = N3.frac (9840697366739097214319201166835983082615516788462610160200454087586980309777485534049724009022301138687920703049) (5297508695213866972660694994678292331665241502684685381459684548455062269367241725760684668285403520473130826063919800125001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5297508695213866972660694994678292331665241502684685381459684548455062269367241725760684668285403520473130826063919800125001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5297508695213866972660694994678292331665241502684685381459684548455062269367241725760684668285403520473130826063919800125001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9840697366739097214319201166835983082615516788462610160200454087586980309777485534049724009022301138687920703049 : Int) * 5297508695213866972660694994678292331665241502684685381459684548455062269367241725760684668285403520473130826063919800125001 = (9840697366739097214319201166835983082615516788462610160200454087586980309777485534049724009022301138687920703049 : Int) * 5297508695213866972660694994678292331665241502684685381459684548455062269367241725760684668285403520473130826063919800125001 := rfl
  have hBridge19 : (q11EdgeS003G024082P05LogP4 * (q11EdgeS003G024082P05LogY ^ 2)) = q11EdgeS003G024082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P05LogY ^ 2) 4 q11EdgeS003G024082P05LogP4 q11EdgeS003G024082P05LogP5 q11EdgeS003G024082P05LogP4_exact hBridge19
theorem q11EdgeS003G024082P05LogP6_exact : (q11EdgeS003G024082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G024082P05LogP6 := by
  have hBridge1 : q11EdgeS003G024082P05LogP6 = N3.frac (246394523801468346366273951235931374139251299276514751346353797313016118919668832924564415820212841576715242545402833935516215772606641) (29436489341643360849753696086348374575995197720007638599462991206365768616708622913659737217262105169700614886775573333102774212363819233205635150001) := rfl
  have hBridge2 : q11EdgeS003G024082P05LogP5 = N3.frac (9840697366739097214319201166835983082615516788462610160200454087586980309777485534049724009022301138687920703049) (5297508695213866972660694994678292331665241502684685381459684548455062269367241725760684668285403520473130826063919800125001) := rfl
  have hBridge3 : q11EdgeS003G024082P05LogY = N3.frac (158235013197) (2357258268749) := rfl
  have hInt4 : (2357258268749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2357258268749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5556666545585532710025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (158235013197 : Int) * (158235013197 : Int) * (5556666545585532710025001 : Int) = (25038319401454764160809 : Int) * 2357258268749 * 2357258268749 := rfl
  have hBridge8 : (q11EdgeS003G024082P05LogY * q11EdgeS003G024082P05LogY) = N3.frac (25038319401454764160809) (5556666545585532710025001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P05LogY ^ 2) = (q11EdgeS003G024082P05LogY * q11EdgeS003G024082P05LogY) := pow_two q11EdgeS003G024082P05LogY
  have hBridge10 : (q11EdgeS003G024082P05LogY ^ 2) = N3.frac (25038319401454764160809) (5556666545585532710025001) := hBridge9.trans hBridge8
  have hInt11 : (5297508695213866972660694994678292331665241502684685381459684548455062269367241725760684668285403520473130826063919800125001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5556666545585532710025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (29436489341643360849753696086348374575995197720007638599462991206365768616708622913659737217262105169700614886775573333102774212363819233205635150001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9840697366739097214319201166835983082615516788462610160200454087586980309777485534049724009022301138687920703049 : Int) * (25038319401454764160809 : Int) * (29436489341643360849753696086348374575995197720007638599462991206365768616708622913659737217262105169700614886775573333102774212363819233205635150001 : Int) = (246394523801468346366273951235931374139251299276514751346353797313016118919668832924564415820212841576715242545402833935516215772606641 : Int) * 5297508695213866972660694994678292331665241502684685381459684548455062269367241725760684668285403520473130826063919800125001 * 5556666545585532710025001 := rfl
  have hBridge15 : (q11EdgeS003G024082P05LogP5 * (q11EdgeS003G024082P05LogY ^ 2)) = N3.frac (246394523801468346366273951235931374139251299276514751346353797313016118919668832924564415820212841576715242545402833935516215772606641) (29436489341643360849753696086348374575995197720007638599462991206365768616708622913659737217262105169700614886775573333102774212363819233205635150001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (29436489341643360849753696086348374575995197720007638599462991206365768616708622913659737217262105169700614886775573333102774212363819233205635150001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (29436489341643360849753696086348374575995197720007638599462991206365768616708622913659737217262105169700614886775573333102774212363819233205635150001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (246394523801468346366273951235931374139251299276514751346353797313016118919668832924564415820212841576715242545402833935516215772606641 : Int) * 29436489341643360849753696086348374575995197720007638599462991206365768616708622913659737217262105169700614886775573333102774212363819233205635150001 = (246394523801468346366273951235931374139251299276514751346353797313016118919668832924564415820212841576715242545402833935516215772606641 : Int) * 29436489341643360849753696086348374575995197720007638599462991206365768616708622913659737217262105169700614886775573333102774212363819233205635150001 := rfl
  have hBridge19 : (q11EdgeS003G024082P05LogP5 * (q11EdgeS003G024082P05LogY ^ 2)) = q11EdgeS003G024082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P05LogY ^ 2) 5 q11EdgeS003G024082P05LogP5 q11EdgeS003G024082P05LogP6 q11EdgeS003G024082P05LogP5_exact hBridge19
def q11EdgeS003G024082P05LogPositive : QI := ⟨((909958916967 : Rat) / 1099511627776), ((909958916969 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G024082P05LogPositive_exact : logPos q11EdgeS003G024082P05LogArgument q11EdgeS003G024082P05LogK = q11EdgeS003G024082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G024082P05LogArgument q11EdgeS003G024082P05LogK q11EdgeS003G024082P05LogDown q11EdgeS003G024082P05LogUp q11EdgeS003G024082P05LogY q11EdgeS003G024082P05LogH0 q11EdgeS003G024082P05LogP6 q11EdgeS003G024082P05LogPositive
    q11EdgeS003G024082P05LogDown_exact q11EdgeS003G024082P05LogUp_exact q11EdgeS003G024082P05LogY_exact q11EdgeS003G024082P05LogH0_exact q11EdgeS003G024082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082P05LogDown = N3.frac (1257746640973) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G024082P05LogUp = N3.frac (628873320487) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G024082P05LogY = N3.frac (158235013197) (2357258268749) := rfl
  have hBridge7 : q11EdgeS003G024082P05LogH0 = N3.frac (2042612544476472411662348410907411201907129195928474731358000639314939926981161378554094657836489519307224033437218638109779052) (2039540847657338784474367572951142547691117978533603871861978551155198973706388064417863597289880355382155368034609123048125385) := rfl
  have hBridge8 : q11EdgeS003G024082P05LogP6 = N3.frac (246394523801468346366273951235931374139251299276514751346353797313016118919668832924564415820212841576715242545402833935516215772606641) (29436489341643360849753696086348374575995197720007638599462991206365768616708622913659737217262105169700614886775573333102774212363819233205635150001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1257746640973 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1257746640972 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G024082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2357258268749 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2357258268748 rfl
  have hInt15 : (0 : Int) * 2357258268749 ≤ (158235013197 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 158235013197 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G024082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2357258268749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2039540847657338784474367572951142547691117978533603871861978551155198973706388064417863597289880355382155368034609123048125385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4807724527591606375474619744981475242731877933282431608705130794573875666769741900571610231856772694825484427141399636111345158854979093365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (158235013197 : Int) * (2042612544476472411662348410907411201907129195928474731358000639314939926981161378554094657836489519307224033437218638109779052 : Int) * (4807724527591606375474619744981475242731877933282431608705130794573875666769741900571610231856772694825484427141399636111345158854979093365 : Int) = (323212822931592361515398117507946190278880219886126197784514260893533956385126287105893880961144118555730781228373860472275255427974149244 : Int) * 2357258268749 * 2039540847657338784474367572951142547691117978533603871861978551155198973706388064417863597289880355382155368034609123048125385 := rfl
  have hBridge21 : (q11EdgeS003G024082P05LogY * q11EdgeS003G024082P05LogH0) = N3.frac (323212822931592361515398117507946190278880219886126197784514260893533956385126287105893880961144118555730781228373860472275255427974149244) (4807724527591606375474619744981475242731877933282431608705130794573875666769741900571610231856772694825484427141399636111345158854979093365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (4807724527591606375474619744981475242731877933282431608705130794573875666769741900571610231856772694825484427141399636111345158854979093365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4807724527591606375474619744981475242731877933282431608705130794573875666769741900571610231856772694825484427141399636111345158854979093365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (323212822931592361515398117507946190278880219886126197784514260893533956385126287105893880961144118555730781228373860472275255427974149244 : Int) * (4807724527591606375474619744981475242731877933282431608705130794573875666769741900571610231856772694825484427141399636111345158854979093365 : Int) = (646425645863184723030796235015892380557760439772252395569028521787067912770252574211787761922288237111461562456747720944550510855948298488 : Int) * 1 * 4807724527591606375474619744981475242731877933282431608705130794573875666769741900571610231856772694825484427141399636111345158854979093365 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G024082P05LogY * q11EdgeS003G024082P05LogH0)) = N3.frac (646425645863184723030796235015892380557760439772252395569028521787067912770252574211787761922288237111461562456747720944550510855948298488) (4807724527591606375474619744981475242731877933282431608705130794573875666769741900571610231856772694825484427141399636111345158854979093365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2357258268749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (29436489341643360849753696086348374575995197720007638599462991206365768616708622913659737217262105169700614886775573333102774212363819233205635150001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (69389407903530619587280283139569466266300606711203158204025797692214782717479285004033424256429552910091634298641364650091737032325778596591904207202298185618749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (158235013197 : Int) * (246394523801468346366273951235931374139251299276514751346353797313016118919668832924564415820212841576715242545402833935516215772606641 : Int) * (69389407903530619587280283139569466266300606711203158204025797692214782717479285004033424256429552910091634298641364650091737032325778596591904207202298185618749 : Int) = (38988240725393874395245125669534935447510773856718708231455466635656168717127519160688038442787974566240406692082873299467607849785911389724841277 : Int) * 2357258268749 * 29436489341643360849753696086348374575995197720007638599462991206365768616708622913659737217262105169700614886775573333102774212363819233205635150001 := rfl
  have hBridge31 : (q11EdgeS003G024082P05LogY * q11EdgeS003G024082P05LogP6) = N3.frac (38988240725393874395245125669534935447510773856718708231455466635656168717127519160688038442787974566240406692082873299467607849785911389724841277) (69389407903530619587280283139569466266300606711203158204025797692214782717479285004033424256429552910091634298641364650091737032325778596591904207202298185618749) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2357258268749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2357258268749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5556666545585532710025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (158235013197 : Int) * (158235013197 : Int) * (5556666545585532710025001 : Int) = (25038319401454764160809 : Int) * 2357258268749 * 2357258268749 := rfl
  have hBridge36 : (q11EdgeS003G024082P05LogY * q11EdgeS003G024082P05LogY) = N3.frac (25038319401454764160809) (5556666545585532710025001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G024082P05LogY ^ 2) = (q11EdgeS003G024082P05LogY * q11EdgeS003G024082P05LogY) := pow_two q11EdgeS003G024082P05LogY
  have hBridge38 : (q11EdgeS003G024082P05LogY ^ 2) = N3.frac (25038319401454764160809) (5556666545585532710025001) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5556666545585532710025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5556666545585532710025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5556666545585532710025001 - (25038319401454764160809 : Int) * 1) * (5556666545585532710025001 : Int) = (5531628226184077945864192 : Int) * 1 * 5556666545585532710025001 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G024082P05LogY ^ 2)) = N3.frac (5531628226184077945864192) (5556666545585532710025001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (69389407903530619587280283139569466266300606711203158204025797692214782717479285004033424256429552910091634298641364650091737032325778596591904207202298185618749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5556666545585532710025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (69076739481930497876823159750003018698604243995161389209206007751530789623193649649313429429257198330708267643592628924477823031298599573651381871521543967735808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5531628226184077945864192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (38988240725393874395245125669534935447510773856718708231455466635656168717127519160688038442787974566240406692082873299467607849785911389724841277 : Int) * 5556666545585532710025001 * (69076739481930497876823159750003018698604243995161389209206007751530789623193649649313429429257198330708267643592628924477823031298599573651381871521543967735808 : Int) = (38988240725393874395245125669534935447510773856718708231455466635656168717127519160688038442787974566240406692082873299467607849785911389724841277 : Int) * 69389407903530619587280283139569466266300606711203158204025797692214782717479285004033424256429552910091634298641364650091737032325778596591904207202298185618749 * (5531628226184077945864192 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G024082P05LogY * q11EdgeS003G024082P05LogP6) / ((1 : Rat) - (q11EdgeS003G024082P05LogY ^ 2))) = N3.frac (38988240725393874395245125669534935447510773856718708231455466635656168717127519160688038442787974566240406692082873299467607849785911389724841277) (69076739481930497876823159750003018698604243995161389209206007751530789623193649649313429429257198330708267643592628924477823031298599573651381871521543967735808) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (69076739481930497876823159750003018698604243995161389209206007751530789623193649649313429429257198330708267643592628924477823031298599573651381871521543967735808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (34538369740965248938411579875001509349302121997580694604603003875765394811596824824656714714628599165354133821796314462238911515649299786825690935760771983867904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (38988240725393874395245125669534935447510773856718708231455466635656168717127519160688038442787974566240406692082873299467607849785911389724841277 : Int) * (34538369740965248938411579875001509349302121997580694604603003875765394811596824824656714714628599165354133821796314462238911515649299786825690935760771983867904 : Int) = (38988240725393874395245125669534935447510773856718708231455466635656168717127519160688038442787974566240406692082873299467607849785911389724841277 : Int) * 1 * 69076739481930497876823159750003018698604243995161389209206007751530789623193649649313429429257198330708267643592628924477823031298599573651381871521543967735808 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G024082P05LogY * q11EdgeS003G024082P05LogP6) / ((1 : Rat) - (q11EdgeS003G024082P05LogY ^ 2)))) = N3.frac (38988240725393874395245125669534935447510773856718708231455466635656168717127519160688038442787974566240406692082873299467607849785911389724841277) (34538369740965248938411579875001509349302121997580694604603003875765394811596824824656714714628599165354133821796314462238911515649299786825690935760771983867904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS003G024082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G024082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS003G024082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G024082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((628873320487 : Int) * 1099511627776 - (1257746640973 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G024082P05LogUp - q11EdgeS003G024082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1257746640973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1257746640973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1257746640973 : Int) = (1 : Int) * 1099511627776 * (1257746640973 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G024082P05LogUp - q11EdgeS003G024082P05LogDown) / q11EdgeS003G024082P05LogDown) = N3.frac (1) (1257746640973) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (4807724527591606375474619744981475242731877933282431608705130794573875666769741900571610231856772694825484427141399636111345158854979093365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (34538369740965248938411579875001509349302121997580694604603003875765394811596824824656714714628599165354133821796314462238911515649299786825690935760771983867904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (13297272350271620841288458251875581099481316969068567422772156492169677002464777557492835165132010678661341521391581067961980933524980417927891010267897213789143040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((646425645863184723030796235015892380557760439772252395569028521787067912770252574211787761922288237111461562456747720944550510855948298488 : Int) * 34538369740965248938411579875001509349302121997580694604603003875765394811596824824656714714628599165354133821796314462238911515649299786825690935760771983867904 - (38988240725393874395245125669534935447510773856718708231455466635656168717127519160688038442787974566240406692082873299467607849785911389724841277 : Int) * 4807724527591606375474619744981475242731877933282431608705130794573875666769741900571610231856772694825484427141399636111345158854979093365) * (13297272350271620841288458251875581099481316969068567422772156492169677002464777557492835165132010678661341521391581067961980933524980417927891010267897213789143040 : Int) = (1787893174393017716134107417152927993472884050887577171662215214038199412759033311333784921122779949863988949097844144397124772679285240650212868012885615499579203 : Int) * 4807724527591606375474619744981475242731877933282431608705130794573875666769741900571610231856772694825484427141399636111345158854979093365 * 34538369740965248938411579875001509349302121997580694604603003875765394811596824824656714714628599165354133821796314462238911515649299786825690935760771983867904 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G024082P05LogY * q11EdgeS003G024082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G024082P05LogY * q11EdgeS003G024082P05LogP6) / ((1 : Rat) - (q11EdgeS003G024082P05LogY ^ 2))))) = N3.frac (1787893174393017716134107417152927993472884050887577171662215214038199412759033311333784921122779949863988949097844144397124772679285240650212868012885615499579203) (13297272350271620841288458251875581099481316969068567422772156492169677002464777557492835165132010678661341521391581067961980933524980417927891010267897213789143040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G024082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (13297272350271620841288458251875581099481316969068567422772156492169677002464777557492835165132010678661341521391581067961980933524980417927891010267897213789143040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1268126711871301731232496094882543668697482773691994421269622468201606464621045833348544613373948161951193000926168543621252148964403192322529889132299157504000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1787893174393017716134107417152927993472884050887577171662215214038199412759033311333784921122779949863988949097844144397124772679285240650212868012885615499579203 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 13297272350271620841288458251875581099481316969068567422772156492169677002464777557492835165132010678661341521391581067961980933524980417927891010267897213789143040) * (1268126711871301731232496094882543668697482773691994421269622468201606464621045833348544613373948161951193000926168543621252148964403192322529889132299157504000000000000000000000 : Int) = (1049505235016013070762385497756728014777852778436598300538287627500284626715530591149074595176055009156075096967859389777019366215200767164902842878620960188492893717741117337043 : Int) * 13297272350271620841288458251875581099481316969068567422772156492169677002464777557492835165132010678661341521391581067961980933524980417927891010267897213789143040 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G024082P05LogY * q11EdgeS003G024082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G024082P05LogY * q11EdgeS003G024082P05LogP6) / ((1 : Rat) - (q11EdgeS003G024082P05LogY ^ 2))))) + ((q11EdgeS003G024082P05LogK : Rat) * L2.lo)) = N3.frac (1049505235016013070762385497756728014777852778436598300538287627500284626715530591149074595176055009156075096967859389777019366215200767164902842878620960188492893717741117337043) (1268126711871301731232496094882543668697482773691994421269622468201606464621045833348544613373948161951193000926168543621252148964403192322529889132299157504000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (4807724527591606375474619744981475242731877933282431608705130794573875666769741900571610231856772694825484427141399636111345158854979093365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (34538369740965248938411579875001509349302121997580694604603003875765394811596824824656714714628599165354133821796314462238911515649299786825690935760771983867904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (13297272350271620841288458251875581099481316969068567422772156492169677002464777557492835165132010678661341521391581067961980933524980417927891010267897213789143040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((646425645863184723030796235015892380557760439772252395569028521787067912770252574211787761922288237111461562456747720944550510855948298488 : Int) * 34538369740965248938411579875001509349302121997580694604603003875765394811596824824656714714628599165354133821796314462238911515649299786825690935760771983867904 + (38988240725393874395245125669534935447510773856718708231455466635656168717127519160688038442787974566240406692082873299467607849785911389724841277 : Int) * 4807724527591606375474619744981475242731877933282431608705130794573875666769741900571610231856772694825484427141399636111345158854979093365) * (13297272350271620841288458251875581099481316969068567422772156492169677002464777557492835165132010678661341521391581067961980933524980417927891010267897213789143040 : Int) = (1787893174393047737079465970436212332219649592787871754958084887443537633468342766583697109312533679653589895838260149510277676491725830708257203164655703627362493 : Int) * 4807724527591606375474619744981475242731877933282431608705130794573875666769741900571610231856772694825484427141399636111345158854979093365 * 34538369740965248938411579875001509349302121997580694604603003875765394811596824824656714714628599165354133821796314462238911515649299786825690935760771983867904 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G024082P05LogY * q11EdgeS003G024082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G024082P05LogY * q11EdgeS003G024082P05LogP6) / ((1 : Rat) - (q11EdgeS003G024082P05LogY ^ 2))))) = N3.frac (1787893174393047737079465970436212332219649592787871754958084887443537633468342766583697109312533679653589895838260149510277676491725830708257203164655703627362493) (13297272350271620841288458251875581099481316969068567422772156492169677002464777557492835165132010678661341521391581067961980933524980417927891010267897213789143040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (13297272350271620841288458251875581099481316969068567422772156492169677002464777557492835165132010678661341521391581067961980933524980417927891010267897213789143040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1257746640973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (13297272350271620841288458251875581099481316969068567422772156492169677002464777557492835165132010678661341521391581067961980933524980417927891010267897213789143040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1787893174393047737079465970436212332219649592787871754958084887443537633468342766583697109312533679653589895838260149510277676491725830708257203164655703627362493 : Int) * 1257746640973 + (1 : Int) * 13297272350271620841288458251875581099481316969068567422772156492169677002464777557492835165132010678661341521391581067961980933524980417927891010267897213789143040) * (13297272350271620841288458251875581099481316969068567422772156492169677002464777557492835165132010678661341521391581067961980933524980417927891010267897213789143040 : Int) = (1787893174403620035121927665937917849420408016490075698597182289653199178771432579189007181850295445875354409671415346459745634868565269081044433891192103289974973 : Int) * 13297272350271620841288458251875581099481316969068567422772156492169677002464777557492835165132010678661341521391581067961980933524980417927891010267897213789143040 * 1257746640973 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G024082P05LogY * q11EdgeS003G024082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G024082P05LogY * q11EdgeS003G024082P05LogP6) / ((1 : Rat) - (q11EdgeS003G024082P05LogY ^ 2))))) + ((q11EdgeS003G024082P05LogUp - q11EdgeS003G024082P05LogDown) / q11EdgeS003G024082P05LogDown)) = N3.frac (1787893174403620035121927665937917849420408016490075698597182289653199178771432579189007181850295445875354409671415346459745634868565269081044433891192103289974973) (13297272350271620841288458251875581099481316969068567422772156492169677002464777557492835165132010678661341521391581067961980933524980417927891010267897213789143040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G024082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (13297272350271620841288458251875581099481316969068567422772156492169677002464777557492835165132010678661341521391581067961980933524980417927891010267897213789143040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1268126711871301731232496094882543668697482773691994421269622468201606464621045833348544613373948161951193000926168543621252148964403192322529889132299157504000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1787893174403620035121927665937917849420408016490075698597182289653199178771432579189007181850295445875354409671415346459745634868565269081044433891192103289974973 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 13297272350271620841288458251875581099481316969068567422772156492169677002464777557492835165132010678661341521391581067961980933524980417927891010267897213789143040) * (1268126711871301731232496094882543668697482773691994421269622468201606464621045833348544613373948161951193000926168543621252148964403192322529889132299157504000000000000000000000 : Int) = (1049505235017024186694956672486577017309744832408306036366157843162675176702863071040602909550023159635282926990547608155208663291490097599586980872608183642808428405762576650797 : Int) * 13297272350271620841288458251875581099481316969068567422772156492169677002464777557492835165132010678661341521391581067961980933524980417927891010267897213789143040 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G024082P05LogY * q11EdgeS003G024082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G024082P05LogY * q11EdgeS003G024082P05LogP6) / ((1 : Rat) - (q11EdgeS003G024082P05LogY ^ 2))))) + ((q11EdgeS003G024082P05LogUp - q11EdgeS003G024082P05LogDown) / q11EdgeS003G024082P05LogDown)) + ((q11EdgeS003G024082P05LogK : Rat) * L2.hi)) = N3.frac (1049505235017024186694956672486577017309744832408306036366157843162675176702863071040602909550023159635282926990547608155208663291490097599586980872608183642808428405762576650797) (1268126711871301731232496094882543668697482773691994421269622468201606464621045833348544613373948161951193000926168543621252148964403192322529889132299157504000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1268126711871301731232496094882543668697482773691994421269622468201606464621045833348544613373948161951193000926168543621252148964403192322529889132299157504000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (909958916967 : Int) * 1268126711871301731232496094882543668697482773691994421269622468201606464621045833348544613373948161951193000926168543621252148964403192322529889132299157504000000000000000000000 ≤ (1049505235016013070762385497756728014777852778436598300538287627500284626715530591149074595176055009156075096967859389777019366215200767164902842878620960188492893717741117337043 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 557379618848487375939708142053607145002066220376276062815877067188908185132919006632867193406813270061163725518315308681576298799590122048976785975522385434100213017163352506368 rfl
  have hInt114 : (1049505235016013070762385497756728014777852778436598300538287627500284626715530591149074595176055009156075096967859389777019366215200767164902842878620960188492893717741117337043 : Int) * 1099511627776 < ((909958916967 : Int)+1) * 1268126711871301731232496094882543668697482773691994421269622468201606464621045833348544613373948161951193000926168543621252148964403192322529889132299157504000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 710747093022814355292787952828936523695416553315718358453745401012698279488126826715677419967134891890029275407853234939675850164813070273553103156776772069899786982836647493631 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G024082P05LogY * q11EdgeS003G024082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G024082P05LogY * q11EdgeS003G024082P05LogP6) / ((1 : Rat) - (q11EdgeS003G024082P05LogY ^ 2))))) + ((q11EdgeS003G024082P05LogK : Rat) * L2.lo))) = N3.frac (909958916967) 1099511627776 := root129_rdn_cert (909958916967 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1268126711871301731232496094882543668697482773691994421269622468201606464621045833348544613373948161951193000926168543621252148964403192322529889132299157504000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((909958916969 : Int)-1) * 1268126711871301731232496094882543668697482773691994421269622468201606464621045833348544613373948161951193000926168543621252148964403192322529889132299157504000000000000000000000 < (1049505235017024186694956672486577017309744832408306036366157843162675176702863071040602909550023159635282926990547608155208663291490097599586980872608183642808428405762576650797 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400986631868766228900005875701641091857001917317257411769458278999132866160958022999502113806780739360616724932419568872443510015881143902746257644342344680367271901779797737471 rfl
  have hInt118 : (1049505235017024186694956672486577017309744832408306036366157843162675176702863071040602909550023159635282926990547608155208663291490097599586980872608183642808428405762576650797 : Int) * 1099511627776 ≤ (909958916969 : Int) * 1268126711871301731232496094882543668697482773691994421269622468201606464621045833348544613373948161951193000926168543621252148964403192322529889132299157504000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 867140080002535502332490219180902576840480856374737009500164189202473598460087810349042499567167422590576275993748974748808638948522048419783631487956812823632728098220202262528 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G024082P05LogY * q11EdgeS003G024082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G024082P05LogY * q11EdgeS003G024082P05LogP6) / ((1 : Rat) - (q11EdgeS003G024082P05LogY ^ 2))))) + ((q11EdgeS003G024082P05LogUp - q11EdgeS003G024082P05LogDown) / q11EdgeS003G024082P05LogDown)) + ((q11EdgeS003G024082P05LogK : Rat) * L2.hi))) = N3.frac (909958916969) 1099511627776 := root129_rup_cert (909958916969 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G024082P05LogPositive.lo = N3.frac (909958916967) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G024082P05LogPositive.hi = N3.frac (909958916969) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (909958916967 : Int) * 1099511627776 = (909958916967 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G024082P05LogY * q11EdgeS003G024082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G024082P05LogY * q11EdgeS003G024082P05LogP6) / ((1 : Rat) - (q11EdgeS003G024082P05LogY ^ 2))))) + ((q11EdgeS003G024082P05LogK : Rat) * L2.lo))) = q11EdgeS003G024082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (909958916969 : Int) * 1099511627776 = (909958916969 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G024082P05LogY * q11EdgeS003G024082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G024082P05LogY * q11EdgeS003G024082P05LogP6) / ((1 : Rat) - (q11EdgeS003G024082P05LogY ^ 2))))) + ((q11EdgeS003G024082P05LogUp - q11EdgeS003G024082P05LogDown) / q11EdgeS003G024082P05LogDown)) + ((q11EdgeS003G024082P05LogK : Rat) * L2.hi))) = q11EdgeS003G024082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G024082P05LogValue : QI := ⟨((909958916967 : Rat) / 1099511627776), ((909958916969 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G024082P05LogValue_exact : logI q11EdgeS003G024082P05LogArgument = q11EdgeS003G024082P05LogValue := by
  refine q11LogI082_exact q11EdgeS003G024082P05LogArgument q11EdgeS003G024082P05LogK q11EdgeS003G024082P05LogPositive q11EdgeS003G024082P05LogValue q11EdgeS003G024082P05LogK_exact q11EdgeS003G024082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082P05LogArgument = N3.frac (14962601276384622639273261653584786919537369) (6540090646723971628466219026898272506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6540090646723971628466219026898272506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6540090646723971628466219026898272506249999 rfl
  have hInt7 : (0 : Int) * 6540090646723971628466219026898272506250000 < (14962601276384622639273261653584786919537369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14962601276384622639273261653584786919537368 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G024082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G024082P05LogPositive.lo = N3.frac (909958916967) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G024082P05LogPositive.hi = N3.frac (909958916969) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G024082P05LogValue.lo = N3.frac (909958916967) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G024082P05LogValue.hi = N3.frac (909958916969) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (909958916967 : Int) * 1099511627776 = (909958916967 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G024082P05LogPositive.lo = q11EdgeS003G024082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (909958916969 : Int) * 1099511627776 = (909958916969 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G024082P05LogPositive.hi = q11EdgeS003G024082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G024082P05AtanMagnitude : Rat := ((289976494797289049401 : Rat) / 66706331725000000000)
def q11EdgeS003G024082P05AtanReduced : Rat := ((66706331725000000000 : Rat) / 289976494797289049401)
def q11EdgeS003G024082P05AtanRatio : Rat := ((-23151167897289049401 : Rat) / 1226612310914156197604)
def q11EdgeS003G024082P05AtanDown : Rat := ((-20752260575 : Rat) / 1099511627776)
def q11EdgeS003G024082P05AtanUp : Rat := ((-10376130287 : Rat) / 549755813888)
def q11EdgeS003G024082P05AtanIndex : Nat := 1
theorem q11EdgeS003G024082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G024082P05AtanArgument = q11EdgeS003G024082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS003G024082P05AtanArgument = N3.frac (289976494797289049401) (66706331725000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (66706331725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66706331724999999999 rfl
  have hInt5 : (0 : Int) * 66706331725000000000 ≤ (289976494797289049401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 289976494797289049401 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G024082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G024082P05AtanMagnitude = N3.frac (289976494797289049401) (66706331725000000000) := rfl
  have hInt8 : (66706331725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (66706331725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (289976494797289049401 : Int) * 66706331725000000000 = (289976494797289049401 : Int) * 66706331725000000000 := rfl
  have hBridge11 : q11EdgeS003G024082P05AtanArgument = q11EdgeS003G024082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G024082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS003G024082P05AtanMagnitude = q11EdgeS003G024082P05AtanReduced := by
  have hBridge1 : q11EdgeS003G024082P05AtanMagnitude = N3.frac (289976494797289049401) (66706331725000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (66706331725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66706331724999999999 rfl
  have hInt5 : (1 : Int) * 66706331725000000000 < (289976494797289049401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223270163072289049400 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G024082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (66706331725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (289976494797289049401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (289976494797289049401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 66706331725000000000 * (289976494797289049401 : Int) = (66706331725000000000 : Int) * 1 * (289976494797289049401 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G024082P05AtanMagnitude) = N3.frac (66706331725000000000) (289976494797289049401) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G024082P05AtanReduced = N3.frac (66706331725000000000) (289976494797289049401) := rfl
  have hInt14 : (289976494797289049401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (289976494797289049401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (66706331725000000000 : Int) * 289976494797289049401 = (66706331725000000000 : Int) * 289976494797289049401 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G024082P05AtanMagnitude) = q11EdgeS003G024082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G024082P05AtanIndex_exact : atIdx q11EdgeS003G024082P05AtanReduced = q11EdgeS003G024082P05AtanIndex := by
  have hBridge1 : q11EdgeS003G024082P05AtanReduced = N3.frac (66706331725000000000) (289976494797289049401) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (289976494797289049401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289976494797289049400 rfl
  have hInt12 : (1 : Int) * 289976494797289049401 ≤ (66706331725000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 243674159002710950599 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G024082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (289976494797289049401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289976494797289049400 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (66706331725000000000 : Int) * 8 < (3 : Int) * 289976494797289049401 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 336278830591867148202 rfl
  have hBridge25 : q11EdgeS003G024082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G024082P05AtanIndex]
theorem q11EdgeS003G024082P05AtanRatio_exact : (q11EdgeS003G024082P05AtanReduced - (q11EdgeS003G024082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS003G024082P05AtanReduced * ((q11EdgeS003G024082P05AtanIndex : Rat) / 4)) = q11EdgeS003G024082P05AtanRatio := by
  have hBridge1 : q11EdgeS003G024082P05AtanReduced = N3.frac (66706331725000000000) (289976494797289049401) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G024082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G024082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G024082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G024082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (289976494797289049401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1159905979189156197604 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((66706331725000000000 : Int) * 4 - (1 : Int) * 289976494797289049401) * (1159905979189156197604 : Int) = (-23151167897289049401 : Int) * 289976494797289049401 * 4 := rfl
  have hBridge16 : (q11EdgeS003G024082P05AtanReduced - ((q11EdgeS003G024082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-23151167897289049401) (1159905979189156197604) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (289976494797289049401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (289976494797289049401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (66706331725000000000 : Int) * (1 : Int) * (289976494797289049401 : Int) = (16676582931250000000 : Int) * 289976494797289049401 * 4 := rfl
  have hBridge22 : (q11EdgeS003G024082P05AtanReduced * ((q11EdgeS003G024082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (16676582931250000000) (289976494797289049401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (289976494797289049401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (289976494797289049401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 289976494797289049401 + (16676582931250000000 : Int) * 1) * (289976494797289049401 : Int) = (306653077728539049401 : Int) * 1 * 289976494797289049401 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G024082P05AtanReduced * ((q11EdgeS003G024082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (306653077728539049401) (289976494797289049401) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1159905979189156197604 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (289976494797289049401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1226612310914156197604 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (306653077728539049401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-23151167897289049401 : Int) * 289976494797289049401 * (1226612310914156197604 : Int) = (-23151167897289049401 : Int) * 1159905979189156197604 * (306653077728539049401 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G024082P05AtanReduced - ((q11EdgeS003G024082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G024082P05AtanReduced * ((q11EdgeS003G024082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-23151167897289049401) (1226612310914156197604) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G024082P05AtanRatio = N3.frac (-23151167897289049401) (1226612310914156197604) := rfl
  have hInt35 : (1226612310914156197604 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1226612310914156197604 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-23151167897289049401 : Int) * 1226612310914156197604 = (-23151167897289049401 : Int) * 1226612310914156197604 := rfl
  have hBridge38 : ((q11EdgeS003G024082P05AtanReduced - ((q11EdgeS003G024082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G024082P05AtanReduced * ((q11EdgeS003G024082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G024082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G024082P05AtanDown_exact : rdn q11EdgeS003G024082P05AtanRatio = q11EdgeS003G024082P05AtanDown := by
  have hBridge1 : q11EdgeS003G024082P05AtanRatio = N3.frac (-23151167897289049401) (1226612310914156197604) := rfl
  have hInt2 : 0 < (1226612310914156197604 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-20752260575 : Int) * 1226612310914156197604 ≤ (-23151167897289049401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 929727984456210900124 rfl
  have hInt4 : (-23151167897289049401 : Int) * 1099511627776 < ((-20752260575 : Int)+1) * 1226612310914156197604 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 296884326457945297479 rfl
  have hBridge5 : (rdn q11EdgeS003G024082P05AtanRatio) = N3.frac (-20752260575) 1099511627776 := root129_rdn_cert (-20752260575 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G024082P05AtanDown = N3.frac (-20752260575) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-20752260575 : Int) * 1099511627776 = (-20752260575 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G024082P05AtanRatio) = q11EdgeS003G024082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G024082P05AtanUp_exact : rup q11EdgeS003G024082P05AtanRatio = q11EdgeS003G024082P05AtanUp := by
  have hBridge1 : q11EdgeS003G024082P05AtanRatio = N3.frac (-23151167897289049401) (1226612310914156197604) := rfl
  have hInt2 : 0 < (1226612310914156197604 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-20752260574 : Int)-1) * 1226612310914156197604 < (-23151167897289049401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 929727984456210900123 rfl
  have hInt4 : (-23151167897289049401 : Int) * 1099511627776 ≤ (-20752260574 : Int) * 1226612310914156197604 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 296884326457945297480 rfl
  have hBridge5 : (rup q11EdgeS003G024082P05AtanRatio) = N3.frac (-20752260574) 1099511627776 := root129_rup_cert (-20752260574 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G024082P05AtanUp = N3.frac (-10376130287) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-20752260574 : Int) * 549755813888 = (-10376130287 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G024082P05AtanRatio) = q11EdgeS003G024082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G024082P05AtanH0 : Rat := ((1789286719491643631276291262643081367382951463483162865578844819857941143773494135881790283895257815413897578414560885160193 : Rat) / (693 * 2 ^ 400))
def q11EdgeS003G024082P05AtanH1 : Rat := ((493307570850920179236262208969715505585186385933004160150782141906605433045227332679849471125274431 : Rat) / (693 * 2 ^ 320))
def q11EdgeS003G024082P05AtanH2 : Rat := ((1224113546755291205088414333651350782937937388445203690854797263302607157893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G024082P05AtanH3 : Rat := ((144648585151205144074389998024210734598918768983999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G024082P05AtanH4 : Rat := ((13294308108890166627792311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G024082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G024082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G024082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G024082P05AtanP1 : Rat := ((430656318972699330625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G024082P05AtanP2 : Rat := ((185464865071115349442198265298323062890625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G024082P05AtanP3 : Rat := ((79871616090294894653190302183952201623174008427460715087890625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G024082P05AtanP4 : Rat := ((34397216175847022372507646079861312294101524078527598134687169383693798980712890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G024082P05AtanP5 : Rat := ((14813378501198468335817588241737793447801399239153673881044159089823108961760918550201954746246337890625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G024082P05AtanP6 : Rat := ((6379475056875454313153305982351917842514898165022854547646410424630650799521707315889156182487659037200803816318511962890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G024082P05AtanH6_exact : hsum (-q11EdgeS003G024082P05AtanDown ^ 2) 6 0 = q11EdgeS003G024082P05AtanH6 := by
  have hBridge1 : q11EdgeS003G024082P05AtanDown = N3.frac (-20752260575) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20752260575 : Int) * (-20752260575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (430656318972699330625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G024082P05AtanDown * q11EdgeS003G024082P05AtanDown) = N3.frac (430656318972699330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P05AtanDown ^ 2) = (q11EdgeS003G024082P05AtanDown * q11EdgeS003G024082P05AtanDown) := pow_two q11EdgeS003G024082P05AtanDown
  have hBridge8 : (q11EdgeS003G024082P05AtanDown ^ 2) = N3.frac (430656318972699330625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P05AtanDown ^ 2)) = N3.frac (-430656318972699330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (430656318972699330625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G024082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G024082P05AtanH5_exact : hsum (-q11EdgeS003G024082P05AtanDown ^ 2) 5 1 = q11EdgeS003G024082P05AtanH5 := by
  have hBridge1 : q11EdgeS003G024082P05AtanDown = N3.frac (-20752260575) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20752260575 : Int) * (-20752260575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (430656318972699330625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G024082P05AtanDown * q11EdgeS003G024082P05AtanDown) = N3.frac (430656318972699330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P05AtanDown ^ 2) = (q11EdgeS003G024082P05AtanDown * q11EdgeS003G024082P05AtanDown) := pow_two q11EdgeS003G024082P05AtanDown
  have hBridge8 : (q11EdgeS003G024082P05AtanDown ^ 2) = N3.frac (430656318972699330625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P05AtanDown ^ 2)) = N3.frac (-430656318972699330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (430656318972699330625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-430656318972699330625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G024082P05AtanDown ^ 2)) * q11EdgeS003G024082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G024082P05AtanDown ^ 2)) * q11EdgeS003G024082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G024082P05AtanDown ^ 2)) * q11EdgeS003G024082P05AtanH6)) = q11EdgeS003G024082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082P05AtanDown ^ 2) 5 0 q11EdgeS003G024082P05AtanH6 q11EdgeS003G024082P05AtanH5 q11EdgeS003G024082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0202699d84ac479d : q11EdgeS003G024082P05AtanH4 = N3.frac (13294308108890166627792311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G024082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P05AtanH4_exact : hsum (-q11EdgeS003G024082P05AtanDown ^ 2) 4 2 = q11EdgeS003G024082P05AtanH4 := by
  have hBridge1 : q11EdgeS003G024082P05AtanDown = N3.frac (-20752260575) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20752260575 : Int) * (-20752260575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (430656318972699330625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G024082P05AtanDown * q11EdgeS003G024082P05AtanDown) = N3.frac (430656318972699330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P05AtanDown ^ 2) = (q11EdgeS003G024082P05AtanDown * q11EdgeS003G024082P05AtanDown) := pow_two q11EdgeS003G024082P05AtanDown
  have hBridge8 : (q11EdgeS003G024082P05AtanDown ^ 2) = N3.frac (430656318972699330625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P05AtanDown ^ 2)) = N3.frac (-430656318972699330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (430656318972699330625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P05AtanH4 = N3.frac (13294308108890166627792311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0202699d84ac479d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-430656318972699330625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-430656318972699330625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G024082P05AtanDown ^ 2)) * q11EdgeS003G024082P05AtanH5) = N3.frac (-430656318972699330625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-430656318972699330625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13294308108890166627792311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G024082P05AtanDown ^ 2)) * q11EdgeS003G024082P05AtanH5)) = N3.frac (13294308108890166627792311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13294308108890166627792311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13294308108890166627792311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G024082P05AtanDown ^ 2)) * q11EdgeS003G024082P05AtanH5)) = q11EdgeS003G024082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082P05AtanDown ^ 2) 4 1 q11EdgeS003G024082P05AtanH5 q11EdgeS003G024082P05AtanH4 q11EdgeS003G024082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4a3c97200c7c664b : q11EdgeS003G024082P05AtanH3 = N3.frac (144648585151205144074389998024210734598918768983999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G024082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P05AtanH3_exact : hsum (-q11EdgeS003G024082P05AtanDown ^ 2) 3 3 = q11EdgeS003G024082P05AtanH3 := by
  have hBridge1 : q11EdgeS003G024082P05AtanDown = N3.frac (-20752260575) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20752260575 : Int) * (-20752260575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (430656318972699330625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G024082P05AtanDown * q11EdgeS003G024082P05AtanDown) = N3.frac (430656318972699330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P05AtanDown ^ 2) = (q11EdgeS003G024082P05AtanDown * q11EdgeS003G024082P05AtanDown) := pow_two q11EdgeS003G024082P05AtanDown
  have hBridge8 : (q11EdgeS003G024082P05AtanDown ^ 2) = N3.frac (430656318972699330625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P05AtanDown ^ 2)) = N3.frac (-430656318972699330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (430656318972699330625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P05AtanH3 = N3.frac (144648585151205144074389998024210734598918768983999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4a3c97200c7c664b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082P05AtanH4 = N3.frac (13294308108890166627792311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0202699d84ac479d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-430656318972699330625 : Int) * (13294308108890166627792311 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-5725277793463546824971487814469192431221824375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082P05AtanDown ^ 2)) * q11EdgeS003G024082P05AtanH4) = N3.frac (-5725277793463546824971487814469192431221824375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-5725277793463546824971487814469192431221824375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144648585151205144074389998024210734598918768983999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G024082P05AtanDown ^ 2)) * q11EdgeS003G024082P05AtanH4)) = N3.frac (144648585151205144074389998024210734598918768983999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144648585151205144074389998024210734598918768983999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144648585151205144074389998024210734598918768983999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G024082P05AtanDown ^ 2)) * q11EdgeS003G024082P05AtanH4)) = q11EdgeS003G024082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082P05AtanDown ^ 2) 3 2 q11EdgeS003G024082P05AtanH4 q11EdgeS003G024082P05AtanH3 q11EdgeS003G024082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_cd7411324c7f1469 : q11EdgeS003G024082P05AtanH2 = N3.frac (1224113546755291205088414333651350782937937388445203690854797263302607157893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G024082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P05AtanH2_exact : hsum (-q11EdgeS003G024082P05AtanDown ^ 2) 2 4 = q11EdgeS003G024082P05AtanH2 := by
  have hBridge1 : q11EdgeS003G024082P05AtanDown = N3.frac (-20752260575) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20752260575 : Int) * (-20752260575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (430656318972699330625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G024082P05AtanDown * q11EdgeS003G024082P05AtanDown) = N3.frac (430656318972699330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P05AtanDown ^ 2) = (q11EdgeS003G024082P05AtanDown * q11EdgeS003G024082P05AtanDown) := pow_two q11EdgeS003G024082P05AtanDown
  have hBridge8 : (q11EdgeS003G024082P05AtanDown ^ 2) = N3.frac (430656318972699330625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P05AtanDown ^ 2)) = N3.frac (-430656318972699330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (430656318972699330625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P05AtanH2 = N3.frac (1224113546755291205088414333651350782937937388445203690854797263302607157893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cd7411324c7f1469
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082P05AtanH3 = N3.frac (144648585151205144074389998024210734598918768983999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4a3c97200c7c664b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-430656318972699330625 : Int) * (144648585151205144074389998024210734598918768983999 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-62293827225827062562166872698349706101790417920049424695166838635669375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082P05AtanDown ^ 2)) * q11EdgeS003G024082P05AtanH3) = N3.frac (-62293827225827062562166872698349706101790417920049424695166838635669375) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-62293827225827062562166872698349706101790417920049424695166838635669375 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224113546755291205088414333651350782937937388445203690854797263302607157893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G024082P05AtanDown ^ 2)) * q11EdgeS003G024082P05AtanH3)) = N3.frac (1224113546755291205088414333651350782937937388445203690854797263302607157893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224113546755291205088414333651350782937937388445203690854797263302607157893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224113546755291205088414333651350782937937388445203690854797263302607157893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G024082P05AtanDown ^ 2)) * q11EdgeS003G024082P05AtanH3)) = q11EdgeS003G024082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082P05AtanDown ^ 2) 2 3 q11EdgeS003G024082P05AtanH3 q11EdgeS003G024082P05AtanH2 q11EdgeS003G024082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7daa8af28ea5ee4f : q11EdgeS003G024082P05AtanH1 = N3.frac (493307570850920179236262208969715505585186385933004160150782141906605433045227332679849471125274431) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G024082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P05AtanH1_exact : hsum (-q11EdgeS003G024082P05AtanDown ^ 2) 1 5 = q11EdgeS003G024082P05AtanH1 := by
  have hBridge1 : q11EdgeS003G024082P05AtanDown = N3.frac (-20752260575) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20752260575 : Int) * (-20752260575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (430656318972699330625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G024082P05AtanDown * q11EdgeS003G024082P05AtanDown) = N3.frac (430656318972699330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P05AtanDown ^ 2) = (q11EdgeS003G024082P05AtanDown * q11EdgeS003G024082P05AtanDown) := pow_two q11EdgeS003G024082P05AtanDown
  have hBridge8 : (q11EdgeS003G024082P05AtanDown ^ 2) = N3.frac (430656318972699330625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P05AtanDown ^ 2)) = N3.frac (-430656318972699330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (430656318972699330625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P05AtanH1 = N3.frac (493307570850920179236262208969715505585186385933004160150782141906605433045227332679849471125274431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7daa8af28ea5ee4f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082P05AtanH2 = N3.frac (1224113546755291205088414333651350782937937388445203690854797263302607157893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cd7411324c7f1469
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-430656318972699330625 : Int) * (1224113546755291205088414333651350782937937388445203690854797263302607157893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-105434446810049796987805155451032888038358731382629706984469500327323610100634375454770957074625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082P05AtanDown ^ 2)) * q11EdgeS003G024082P05AtanH2) = N3.frac (-105434446810049796987805155451032888038358731382629706984469500327323610100634375454770957074625) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-105434446810049796987805155451032888038358731382629706984469500327323610100634375454770957074625 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493307570850920179236262208969715505585186385933004160150782141906605433045227332679849471125274431 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G024082P05AtanDown ^ 2)) * q11EdgeS003G024082P05AtanH2)) = N3.frac (493307570850920179236262208969715505585186385933004160150782141906605433045227332679849471125274431) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493307570850920179236262208969715505585186385933004160150782141906605433045227332679849471125274431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493307570850920179236262208969715505585186385933004160150782141906605433045227332679849471125274431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G024082P05AtanDown ^ 2)) * q11EdgeS003G024082P05AtanH2)) = q11EdgeS003G024082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082P05AtanDown ^ 2) 1 4 q11EdgeS003G024082P05AtanH2 q11EdgeS003G024082P05AtanH1 q11EdgeS003G024082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_235b9fe6c13c9c25 : q11EdgeS003G024082P05AtanH0 = N3.frac (1789286719491643631276291262643081367382951463483162865578844819857941143773494135881790283895257815413897578414560885160193) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G024082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P05AtanH0_exact : hsum (-q11EdgeS003G024082P05AtanDown ^ 2) 0 6 = q11EdgeS003G024082P05AtanH0 := by
  have hBridge1 : q11EdgeS003G024082P05AtanDown = N3.frac (-20752260575) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20752260575 : Int) * (-20752260575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (430656318972699330625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G024082P05AtanDown * q11EdgeS003G024082P05AtanDown) = N3.frac (430656318972699330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P05AtanDown ^ 2) = (q11EdgeS003G024082P05AtanDown * q11EdgeS003G024082P05AtanDown) := pow_two q11EdgeS003G024082P05AtanDown
  have hBridge8 : (q11EdgeS003G024082P05AtanDown ^ 2) = N3.frac (430656318972699330625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P05AtanDown ^ 2)) = N3.frac (-430656318972699330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (430656318972699330625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P05AtanH0 = N3.frac (1789286719491643631276291262643081367382951463483162865578844819857941143773494135881790283895257815413897578414560885160193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_235b9fe6c13c9c25
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082P05AtanH1 = N3.frac (493307570850920179236262208969715505585186385933004160150782141906605433045227332679849471125274431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7daa8af28ea5ee4f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-430656318972699330625 : Int) * (493307570850920179236262208969715505585186385933004160150782141906605433045227332679849471125274431 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-212446022584021355260723555005861527534650947489028812802114224727658284176811996553945927877701771183319762553127749375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082P05AtanDown ^ 2)) * q11EdgeS003G024082P05AtanH1) = N3.frac (-212446022584021355260723555005861527534650947489028812802114224727658284176811996553945927877701771183319762553127749375) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-212446022584021355260723555005861527534650947489028812802114224727658284176811996553945927877701771183319762553127749375 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1789286719491643631276291262643081367382951463483162865578844819857941143773494135881790283895257815413897578414560885160193 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G024082P05AtanDown ^ 2)) * q11EdgeS003G024082P05AtanH1)) = N3.frac (1789286719491643631276291262643081367382951463483162865578844819857941143773494135881790283895257815413897578414560885160193) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1789286719491643631276291262643081367382951463483162865578844819857941143773494135881790283895257815413897578414560885160193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1789286719491643631276291262643081367382951463483162865578844819857941143773494135881790283895257815413897578414560885160193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G024082P05AtanDown ^ 2)) * q11EdgeS003G024082P05AtanH1)) = q11EdgeS003G024082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082P05AtanDown ^ 2) 0 5 q11EdgeS003G024082P05AtanH1 q11EdgeS003G024082P05AtanH0 q11EdgeS003G024082P05AtanH1_exact hBridge33
theorem q11EdgeS003G024082P05AtanP0_exact : (q11EdgeS003G024082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G024082P05AtanP0 := by
  have hBridge1 : q11EdgeS003G024082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G024082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_138784d90b3b9926 : q11EdgeS003G024082P05AtanP1 = N3.frac (430656318972699330625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G024082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P05AtanP1_exact : (q11EdgeS003G024082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G024082P05AtanP1 := by
  have hBridge1 : q11EdgeS003G024082P05AtanP1 = N3.frac (430656318972699330625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_138784d90b3b9926
  have hBridge2 : q11EdgeS003G024082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G024082P05AtanDown = N3.frac (-20752260575) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20752260575 : Int) * (-20752260575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (430656318972699330625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G024082P05AtanDown * q11EdgeS003G024082P05AtanDown) = N3.frac (430656318972699330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P05AtanDown ^ 2) = (q11EdgeS003G024082P05AtanDown * q11EdgeS003G024082P05AtanDown) := pow_two q11EdgeS003G024082P05AtanDown
  have hBridge10 : (q11EdgeS003G024082P05AtanDown ^ 2) = N3.frac (430656318972699330625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (430656318972699330625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (430656318972699330625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P05AtanP0 * (q11EdgeS003G024082P05AtanDown ^ 2)) = N3.frac (430656318972699330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (430656318972699330625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (430656318972699330625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082P05AtanP0 * (q11EdgeS003G024082P05AtanDown ^ 2)) = q11EdgeS003G024082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P05AtanDown ^ 2) 0 q11EdgeS003G024082P05AtanP0 q11EdgeS003G024082P05AtanP1 q11EdgeS003G024082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_880e2a82af5f6692 : q11EdgeS003G024082P05AtanP2 = N3.frac (185464865071115349442198265298323062890625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G024082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P05AtanP2_exact : (q11EdgeS003G024082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G024082P05AtanP2 := by
  have hBridge1 : q11EdgeS003G024082P05AtanP2 = N3.frac (185464865071115349442198265298323062890625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_880e2a82af5f6692
  have hBridge2 : q11EdgeS003G024082P05AtanP1 = N3.frac (430656318972699330625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_138784d90b3b9926
  have hBridge3 : q11EdgeS003G024082P05AtanDown = N3.frac (-20752260575) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20752260575 : Int) * (-20752260575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (430656318972699330625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G024082P05AtanDown * q11EdgeS003G024082P05AtanDown) = N3.frac (430656318972699330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P05AtanDown ^ 2) = (q11EdgeS003G024082P05AtanDown * q11EdgeS003G024082P05AtanDown) := pow_two q11EdgeS003G024082P05AtanDown
  have hBridge10 : (q11EdgeS003G024082P05AtanDown ^ 2) = N3.frac (430656318972699330625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (430656318972699330625 : Int) * (430656318972699330625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (185464865071115349442198265298323062890625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P05AtanP1 * (q11EdgeS003G024082P05AtanDown ^ 2)) = N3.frac (185464865071115349442198265298323062890625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (185464865071115349442198265298323062890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (185464865071115349442198265298323062890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082P05AtanP1 * (q11EdgeS003G024082P05AtanDown ^ 2)) = q11EdgeS003G024082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P05AtanDown ^ 2) 1 q11EdgeS003G024082P05AtanP1 q11EdgeS003G024082P05AtanP2 q11EdgeS003G024082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_aaea0aefcde491a5 : q11EdgeS003G024082P05AtanP3 = N3.frac (79871616090294894653190302183952201623174008427460715087890625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G024082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P05AtanP3_exact : (q11EdgeS003G024082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G024082P05AtanP3 := by
  have hBridge1 : q11EdgeS003G024082P05AtanP3 = N3.frac (79871616090294894653190302183952201623174008427460715087890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_aaea0aefcde491a5
  have hBridge2 : q11EdgeS003G024082P05AtanP2 = N3.frac (185464865071115349442198265298323062890625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_880e2a82af5f6692
  have hBridge3 : q11EdgeS003G024082P05AtanDown = N3.frac (-20752260575) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20752260575 : Int) * (-20752260575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (430656318972699330625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G024082P05AtanDown * q11EdgeS003G024082P05AtanDown) = N3.frac (430656318972699330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P05AtanDown ^ 2) = (q11EdgeS003G024082P05AtanDown * q11EdgeS003G024082P05AtanDown) := pow_two q11EdgeS003G024082P05AtanDown
  have hBridge10 : (q11EdgeS003G024082P05AtanDown ^ 2) = N3.frac (430656318972699330625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (185464865071115349442198265298323062890625 : Int) * (430656318972699330625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (79871616090294894653190302183952201623174008427460715087890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P05AtanP2 * (q11EdgeS003G024082P05AtanDown ^ 2)) = N3.frac (79871616090294894653190302183952201623174008427460715087890625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (79871616090294894653190302183952201623174008427460715087890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (79871616090294894653190302183952201623174008427460715087890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082P05AtanP2 * (q11EdgeS003G024082P05AtanDown ^ 2)) = q11EdgeS003G024082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P05AtanDown ^ 2) 2 q11EdgeS003G024082P05AtanP2 q11EdgeS003G024082P05AtanP3 q11EdgeS003G024082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4456cd28c7801467 : q11EdgeS003G024082P05AtanP4 = N3.frac (34397216175847022372507646079861312294101524078527598134687169383693798980712890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G024082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P05AtanP4_exact : (q11EdgeS003G024082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G024082P05AtanP4 := by
  have hBridge1 : q11EdgeS003G024082P05AtanP4 = N3.frac (34397216175847022372507646079861312294101524078527598134687169383693798980712890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4456cd28c7801467
  have hBridge2 : q11EdgeS003G024082P05AtanP3 = N3.frac (79871616090294894653190302183952201623174008427460715087890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_aaea0aefcde491a5
  have hBridge3 : q11EdgeS003G024082P05AtanDown = N3.frac (-20752260575) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20752260575 : Int) * (-20752260575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (430656318972699330625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G024082P05AtanDown * q11EdgeS003G024082P05AtanDown) = N3.frac (430656318972699330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P05AtanDown ^ 2) = (q11EdgeS003G024082P05AtanDown * q11EdgeS003G024082P05AtanDown) := pow_two q11EdgeS003G024082P05AtanDown
  have hBridge10 : (q11EdgeS003G024082P05AtanDown ^ 2) = N3.frac (430656318972699330625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (79871616090294894653190302183952201623174008427460715087890625 : Int) * (430656318972699330625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (34397216175847022372507646079861312294101524078527598134687169383693798980712890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P05AtanP3 * (q11EdgeS003G024082P05AtanDown ^ 2)) = N3.frac (34397216175847022372507646079861312294101524078527598134687169383693798980712890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34397216175847022372507646079861312294101524078527598134687169383693798980712890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (34397216175847022372507646079861312294101524078527598134687169383693798980712890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082P05AtanP3 * (q11EdgeS003G024082P05AtanDown ^ 2)) = q11EdgeS003G024082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P05AtanDown ^ 2) 3 q11EdgeS003G024082P05AtanP3 q11EdgeS003G024082P05AtanP4 q11EdgeS003G024082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e11956f4b3460e21 : q11EdgeS003G024082P05AtanP5 = N3.frac (14813378501198468335817588241737793447801399239153673881044159089823108961760918550201954746246337890625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G024082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P05AtanP5_exact : (q11EdgeS003G024082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G024082P05AtanP5 := by
  have hBridge1 : q11EdgeS003G024082P05AtanP5 = N3.frac (14813378501198468335817588241737793447801399239153673881044159089823108961760918550201954746246337890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e11956f4b3460e21
  have hBridge2 : q11EdgeS003G024082P05AtanP4 = N3.frac (34397216175847022372507646079861312294101524078527598134687169383693798980712890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4456cd28c7801467
  have hBridge3 : q11EdgeS003G024082P05AtanDown = N3.frac (-20752260575) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20752260575 : Int) * (-20752260575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (430656318972699330625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G024082P05AtanDown * q11EdgeS003G024082P05AtanDown) = N3.frac (430656318972699330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P05AtanDown ^ 2) = (q11EdgeS003G024082P05AtanDown * q11EdgeS003G024082P05AtanDown) := pow_two q11EdgeS003G024082P05AtanDown
  have hBridge10 : (q11EdgeS003G024082P05AtanDown ^ 2) = N3.frac (430656318972699330625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34397216175847022372507646079861312294101524078527598134687169383693798980712890625 : Int) * (430656318972699330625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (14813378501198468335817588241737793447801399239153673881044159089823108961760918550201954746246337890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P05AtanP4 * (q11EdgeS003G024082P05AtanDown ^ 2)) = N3.frac (14813378501198468335817588241737793447801399239153673881044159089823108961760918550201954746246337890625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14813378501198468335817588241737793447801399239153673881044159089823108961760918550201954746246337890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (14813378501198468335817588241737793447801399239153673881044159089823108961760918550201954746246337890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082P05AtanP4 * (q11EdgeS003G024082P05AtanDown ^ 2)) = q11EdgeS003G024082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P05AtanDown ^ 2) 4 q11EdgeS003G024082P05AtanP4 q11EdgeS003G024082P05AtanP5 q11EdgeS003G024082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2edbf8055f9790e8 : q11EdgeS003G024082P05AtanP6 = N3.frac (6379475056875454313153305982351917842514898165022854547646410424630650799521707315889156182487659037200803816318511962890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G024082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P05AtanP6_exact : (q11EdgeS003G024082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G024082P05AtanP6 := by
  have hBridge1 : q11EdgeS003G024082P05AtanP6 = N3.frac (6379475056875454313153305982351917842514898165022854547646410424630650799521707315889156182487659037200803816318511962890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2edbf8055f9790e8
  have hBridge2 : q11EdgeS003G024082P05AtanP5 = N3.frac (14813378501198468335817588241737793447801399239153673881044159089823108961760918550201954746246337890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e11956f4b3460e21
  have hBridge3 : q11EdgeS003G024082P05AtanDown = N3.frac (-20752260575) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20752260575 : Int) * (-20752260575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (430656318972699330625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G024082P05AtanDown * q11EdgeS003G024082P05AtanDown) = N3.frac (430656318972699330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P05AtanDown ^ 2) = (q11EdgeS003G024082P05AtanDown * q11EdgeS003G024082P05AtanDown) := pow_two q11EdgeS003G024082P05AtanDown
  have hBridge10 : (q11EdgeS003G024082P05AtanDown ^ 2) = N3.frac (430656318972699330625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14813378501198468335817588241737793447801399239153673881044159089823108961760918550201954746246337890625 : Int) * (430656318972699330625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (6379475056875454313153305982351917842514898165022854547646410424630650799521707315889156182487659037200803816318511962890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P05AtanP5 * (q11EdgeS003G024082P05AtanDown ^ 2)) = N3.frac (6379475056875454313153305982351917842514898165022854547646410424630650799521707315889156182487659037200803816318511962890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6379475056875454313153305982351917842514898165022854547646410424630650799521707315889156182487659037200803816318511962890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (6379475056875454313153305982351917842514898165022854547646410424630650799521707315889156182487659037200803816318511962890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082P05AtanP5 * (q11EdgeS003G024082P05AtanDown ^ 2)) = q11EdgeS003G024082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P05AtanDown ^ 2) 5 q11EdgeS003G024082P05AtanP5 q11EdgeS003G024082P05AtanP6 q11EdgeS003G024082P05AtanP5_exact hBridge19
def q11EdgeS003G024082P05AtanSeries : QI := ⟨((-583563816506473947246140029391275933658959154262900853172996678176814575117012694409427016847611179494350833735879568978112282557700601700056958200284202597675 : Rat) / (9009 * 2 ^ 520)), ((-583563816478350114556159764877964302786458420847255228442047411760388790998781048676335618690303761725806567736515311528881952138673075957496326919368525808341 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS003G024082P05AtanShifted : QI := ⟨((3333942534519383049343956490892327426832512682049845198543387601067973487099339278838263177398857936878774070767295930104131890973475546249375009736449906775598978205122034649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3333942534532793537831116804800631781402316243124373843212600709624442842945489852109487178661778746215491869859628437015896413949565680294316465229807147468425001030780191783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G024082P05AtanPositive : QI := ⟨((19827430443927703392141851823064766675527116570807552714675181617048174311239211800499118769038108605271184956138224657394332801510166415112787306748807796675059918701365820377 : Rat) / (4295825958251953125 * 2 ^ 520)), ((19827430443941113880702737076939411885364292196828880961250194046086648593806499803608287943730553697270261205884967340685528169829519520857033857902719741132929533289655698471 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G024082P05AtanValue : QI := ⟨((1478501734417 : Rat) / 1099511627776), ((1478501734419 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f99b23e247362e48 : q11EdgeS003G024082P05AtanSeries.lo = N3.frac (-583563816506473947246140029391275933658959154262900853172996678176814575117012694409427016847611179494350833735879568978112282557700601700056958200284202597675) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G024082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_44000a387b42e46a : q11EdgeS003G024082P05AtanSeries.hi = N3.frac (-583563816478350114556159764877964302786458420847255228442047411760388790998781048676335618690303761725806567736515311528881952138673075957496326919368525808341) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G024082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P05AtanSeries_exact : atser q11EdgeS003G024082P05AtanRatio = q11EdgeS003G024082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G024082P05AtanRatio q11EdgeS003G024082P05AtanDown q11EdgeS003G024082P05AtanUp q11EdgeS003G024082P05AtanH0 q11EdgeS003G024082P05AtanP6 q11EdgeS003G024082P05AtanSeries
    q11EdgeS003G024082P05AtanDown_exact q11EdgeS003G024082P05AtanUp_exact q11EdgeS003G024082P05AtanH0_exact q11EdgeS003G024082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082P05AtanDown = N3.frac (-20752260575) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G024082P05AtanUp = N3.frac (-10376130287) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G024082P05AtanH0 = N3.frac (1789286719491643631276291262643081367382951463483162865578844819857941143773494135881790283895257815413897578414560885160193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_235b9fe6c13c9c25
  have hBridge7 : q11EdgeS003G024082P05AtanP6 = N3.frac (6379475056875454313153305982351917842514898165022854547646410424630650799521707315889156182487659037200803816318511962890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2edbf8055f9790e8
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-20752260575 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20752260574 rfl
  have hBridge11 : q11EdgeS003G024082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-20752260575 : Int) * (1789286719491643631276291262643081367382951463483162865578844819857941143773494135881790283895257815413897578414560885160193 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (-37131744246277520171284816101964987756858314582780192911655885909180929098601089086053369368897616192274454023620462863046975753290975 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G024082P05AtanDown * q11EdgeS003G024082P05AtanH0) = N3.frac (-37131744246277520171284816101964987756858314582780192911655885909180929098601089086053369368897616192274454023620462863046975753290975) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G024082P05AtanDown) = N3.frac (20752260575) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-20752260575) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (20752260575 : Int) * (6379475056875454313153305982351917842514898165022854547646410424630650799521707315889156182487659037200803816318511962890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (132388528711992373228065055668473350418860980040143628403082062095331663523506555588215606915856152061744699395696197450160980224609375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G024082P05AtanDown) * q11EdgeS003G024082P05AtanP6) = N3.frac (132388528711992373228065055668473350418860980040143628403082062095331663523506555588215606915856152061744699395696197450160980224609375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (132388528711992373228065055668473350418860980040143628403082062095331663523506555588215606915856152061744699395696197450160980224609375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (132388528711992373228065055668473350418860980040143628403082062095331663523506555588215606915856152061744699395696197450160980224609375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G024082P05AtanDown) * q11EdgeS003G024082P05AtanP6) / (13 : Rat)) = N3.frac (132388528711992373228065055668473350418860980040143628403082062095331663523506555588215606915856152061744699395696197450160980224609375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-37131744246277520171284816101964987756858314582780192911655885909180929098601089086053369368897616192274454023620462863046975753290975 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (132388528711992373228065055668473350418860980040143628403082062095331663523506555588215606915856152061744699395696197450160980224609375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-583563816506473947246140029391275933658959154262900853172996678176814575117012694409427016847611179494350833735879568978112282557700601700056958200284202597675 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G024082P05AtanDown * q11EdgeS003G024082P05AtanH0) - (((-q11EdgeS003G024082P05AtanDown) * q11EdgeS003G024082P05AtanP6) / (13 : Rat))) = N3.frac (-583563816506473947246140029391275933658959154262900853172996678176814575117012694409427016847611179494350833735879568978112282557700601700056958200284202597675) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-37131744246277520171284816101964987756858314582780192911655885909180929098601089086053369368897616192274454023620462863046975753290975 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (132388528711992373228065055668473350418860980040143628403082062095331663523506555588215606915856152061744699395696197450160980224609375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-583563816506473947245956538890481112229665056095744349109316136858478936048046022671362887161967599408305566904694192351354704404338166770391035081692894003925 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G024082P05AtanDown * q11EdgeS003G024082P05AtanH0) + (((-q11EdgeS003G024082P05AtanDown) * q11EdgeS003G024082P05AtanP6) / (13 : Rat))) = N3.frac (-583563816506473947245956538890481112229665056095744349109316136858478936048046022671362887161967599408305566904694192351354704404338166770391035081692894003925) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-10376130287 : Int) * 1099511627776 - (-20752260575 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G024082P05AtanUp - q11EdgeS003G024082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-583563816506473947245956538890481112229665056095744349109316136858478936048046022671362887161967599408305566904694192351354704404338166770391035081692894003925 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-583563816478350114556159764877964302786458420847255228442047411760388790998781048676335618690303761725806567736515311528881952138673075957496326919368525808341 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G024082P05AtanDown * q11EdgeS003G024082P05AtanH0) + (((-q11EdgeS003G024082P05AtanDown) * q11EdgeS003G024082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G024082P05AtanUp - q11EdgeS003G024082P05AtanDown)) = N3.frac (-583563816478350114556159764877964302786458420847255228442047411760388790998781048676335618690303761725806567736515311528881952138673075957496326919368525808341) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G024082P05AtanSeries.lo = N3.frac (-583563816506473947246140029391275933658959154262900853172996678176814575117012694409427016847611179494350833735879568978112282557700601700056958200284202597675) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f99b23e247362e48
  have hBridge53 : q11EdgeS003G024082P05AtanSeries.hi = N3.frac (-583563816478350114556159764877964302786458420847255228442047411760388790998781048676335618690303761725806567736515311528881952138673075957496326919368525808341) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_44000a387b42e46a
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-583563816506473947246140029391275933658959154262900853172996678176814575117012694409427016847611179494350833735879568978112282557700601700056958200284202597675 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-583563816506473947246140029391275933658959154262900853172996678176814575117012694409427016847611179494350833735879568978112282557700601700056958200284202597675 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G024082P05AtanDown * q11EdgeS003G024082P05AtanH0) - (((-q11EdgeS003G024082P05AtanDown) * q11EdgeS003G024082P05AtanP6) / (13 : Rat))) = q11EdgeS003G024082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-583563816478350114556159764877964302786458420847255228442047411760388790998781048676335618690303761725806567736515311528881952138673075957496326919368525808341 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-583563816478350114556159764877964302786458420847255228442047411760388790998781048676335618690303761725806567736515311528881952138673075957496326919368525808341 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G024082P05AtanDown * q11EdgeS003G024082P05AtanH0) + (((-q11EdgeS003G024082P05AtanDown) * q11EdgeS003G024082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G024082P05AtanUp - q11EdgeS003G024082P05AtanDown)) = q11EdgeS003G024082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_2660f7f0a212f5e6 : q11EdgeS003G024082P05AtanShifted.lo = N3.frac (3333942534519383049343956490892327426832512682049845198543387601067973487099339278838263177398857936878774070767295930104131890973475546249375009736449906775598978205122034649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G024082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b6b17bd896014825 : q11EdgeS003G024082P05AtanShifted.hi = N3.frac (3333942534532793537831116804800631781402316243124373843212600709624442842945489852109487178661778746215491869859628437015896413949565680294316465229807147468425001030780191783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G024082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P05AtanShifted_exact : atanS q11EdgeS003G024082P05AtanReduced = q11EdgeS003G024082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G024082P05AtanReduced q11EdgeS003G024082P05AtanRatio q11EdgeS003G024082P05AtanIndex q11EdgeS003G024082P05AtanSeries q11EdgeS003G024082P05AtanShifted
    q11EdgeS003G024082P05AtanIndex_exact q11EdgeS003G024082P05AtanRatio_exact q11EdgeS003G024082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G024082P05AtanSeries.lo = N3.frac (-583563816506473947246140029391275933658959154262900853172996678176814575117012694409427016847611179494350833735879568978112282557700601700056958200284202597675) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f99b23e247362e48
  have hBridge9 : q11EdgeS003G024082P05AtanSeries.hi = N3.frac (-583563816478350114556159764877964302786458420847255228442047411760388790998781048676335618690303761725806567736515311528881952138673075957496326919368525808341) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_44000a387b42e46a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-583563816506473947246140029391275933658959154262900853172996678176814575117012694409427016847611179494350833735879568978112282557700601700056958200284202597675 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3333942534519383049343956490892327426832512682049845198543387601067973487099339278838263177398857936878774070767295930104131890973475546249375009736449906775598978205122034649 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G024082P05AtanSeries.lo) = N3.frac (3333942534519383049343956490892327426832512682049845198543387601067973487099339278838263177398857936878774070767295930104131890973475546249375009736449906775598978205122034649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-583563816478350114556159764877964302786458420847255228442047411760388790998781048676335618690303761725806567736515311528881952138673075957496326919368525808341 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3333942534532793537831116804800631781402316243124373843212600709624442842945489852109487178661778746215491869859628437015896413949565680294316465229807147468425001030780191783 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G024082P05AtanSeries.hi) = N3.frac (3333942534532793537831116804800631781402316243124373843212600709624442842945489852109487178661778746215491869859628437015896413949565680294316465229807147468425001030780191783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G024082P05AtanShifted.lo = N3.frac (3333942534519383049343956490892327426832512682049845198543387601067973487099339278838263177398857936878774070767295930104131890973475546249375009736449906775598978205122034649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2660f7f0a212f5e6
  have hBridge21 : q11EdgeS003G024082P05AtanShifted.hi = N3.frac (3333942534532793537831116804800631781402316243124373843212600709624442842945489852109487178661778746215491869859628437015896413949565680294316465229807147468425001030780191783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b6b17bd896014825
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3333942534519383049343956490892327426832512682049845198543387601067973487099339278838263177398857936878774070767295930104131890973475546249375009736449906775598978205122034649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3333942534519383049343956490892327426832512682049845198543387601067973487099339278838263177398857936878774070767295930104131890973475546249375009736449906775598978205122034649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G024082P05AtanSeries.lo) = q11EdgeS003G024082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3333942534532793537831116804800631781402316243124373843212600709624442842945489852109487178661778746215491869859628437015896413949565680294316465229807147468425001030780191783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3333942534532793537831116804800631781402316243124373843212600709624442842945489852109487178661778746215491869859628437015896413949565680294316465229807147468425001030780191783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G024082P05AtanSeries.hi) = q11EdgeS003G024082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G024082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6c8a7e18aaf3d558 : q11EdgeS003G024082P05AtanPositive.lo = N3.frac (19827430443927703392141851823064766675527116570807552714675181617048174311239211800499118769038108605271184956138224657394332801510166415112787306748807796675059918701365820377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G024082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1ca793717a81b613 : q11EdgeS003G024082P05AtanPositive.hi = N3.frac (19827430443941113880702737076939411885364292196828880961250194046086648593806499803608287943730553697270261205884967340685528169829519520857033857902719741132929533289655698471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G024082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P05AtanPositive_exact : atanP q11EdgeS003G024082P05AtanMagnitude = q11EdgeS003G024082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G024082P05AtanMagnitude q11EdgeS003G024082P05AtanReduced q11EdgeS003G024082P05AtanShifted q11EdgeS003G024082P05AtanPositive
    q11EdgeS003G024082P05AtanReduced_exact q11EdgeS003G024082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082P05AtanMagnitude = N3.frac (289976494797289049401) (66706331725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (66706331725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66706331724999999999 rfl
  have hInt7 : (1 : Int) * 66706331725000000000 < (289976494797289049401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223270163072289049400 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G024082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G024082P05AtanShifted.lo = N3.frac (3333942534519383049343956490892327426832512682049845198543387601067973487099339278838263177398857936878774070767295930104131890973475546249375009736449906775598978205122034649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2660f7f0a212f5e6
  have hBridge24 : q11EdgeS003G024082P05AtanShifted.hi = N3.frac (3333942534532793537831116804800631781402316243124373843212600709624442842945489852109487178661778746215491869859628437015896413949565680294316465229807147468425001030780191783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b6b17bd896014825
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3333942534532793537831116804800631781402316243124373843212600709624442842945489852109487178661778746215491869859628437015896413949565680294316465229807147468425001030780191783 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19827430443927703392141851823064766675527116570807552714675181617048174311239211800499118769038108605271184956138224657394332801510166415112787306748807796675059918701365820377 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G024082P05AtanShifted.hi) = N3.frac (19827430443927703392141851823064766675527116570807552714675181617048174311239211800499118769038108605271184956138224657394332801510166415112787306748807796675059918701365820377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3333942534519383049343956490892327426832512682049845198543387601067973487099339278838263177398857936878774070767295930104131890973475546249375009736449906775598978205122034649 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19827430443941113880702737076939411885364292196828880961250194046086648593806499803608287943730553697270261205884967340685528169829519520857033857902719741132929533289655698471 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G024082P05AtanShifted.lo) = N3.frac (19827430443941113880702737076939411885364292196828880961250194046086648593806499803608287943730553697270261205884967340685528169829519520857033857902719741132929533289655698471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G024082P05AtanPositive.lo = N3.frac (19827430443927703392141851823064766675527116570807552714675181617048174311239211800499118769038108605271184956138224657394332801510166415112787306748807796675059918701365820377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6c8a7e18aaf3d558
  have hBridge46 : q11EdgeS003G024082P05AtanPositive.hi = N3.frac (19827430443941113880702737076939411885364292196828880961250194046086648593806499803608287943730553697270261205884967340685528169829519520857033857902719741132929533289655698471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ca793717a81b613
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (19827430443927703392141851823064766675527116570807552714675181617048174311239211800499118769038108605271184956138224657394332801510166415112787306748807796675059918701365820377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19827430443927703392141851823064766675527116570807552714675181617048174311239211800499118769038108605271184956138224657394332801510166415112787306748807796675059918701365820377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G024082P05AtanShifted.hi) = q11EdgeS003G024082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (19827430443941113880702737076939411885364292196828880961250194046086648593806499803608287943730553697270261205884967340685528169829519520857033857902719741132929533289655698471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19827430443941113880702737076939411885364292196828880961250194046086648593806499803608287943730553697270261205884967340685528169829519520857033857902719741132929533289655698471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G024082P05AtanShifted.lo) = q11EdgeS003G024082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G024082P05AtanValue_exact : atanI q11EdgeS003G024082P05AtanArgument = q11EdgeS003G024082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G024082P05AtanArgument q11EdgeS003G024082P05AtanMagnitude q11EdgeS003G024082P05AtanPositive q11EdgeS003G024082P05AtanValue
    q11EdgeS003G024082P05AtanMagnitude_exact q11EdgeS003G024082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082P05AtanArgument = N3.frac (289976494797289049401) (66706331725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (66706331725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66706331724999999999 rfl
  have hInt7 : (0 : Int) * 66706331725000000000 ≤ (289976494797289049401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 289976494797289049401 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G024082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G024082P05AtanPositive.lo = N3.frac (19827430443927703392141851823064766675527116570807552714675181617048174311239211800499118769038108605271184956138224657394332801510166415112787306748807796675059918701365820377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6c8a7e18aaf3d558
  have hBridge10 : q11EdgeS003G024082P05AtanPositive.hi = N3.frac (19827430443941113880702737076939411885364292196828880961250194046086648593806499803608287943730553697270261205884967340685528169829519520857033857902719741132929533289655698471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ca793717a81b613
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1478501734417 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (19827430443927703392141851823064766675527116570807552714675181617048174311239211800499118769038108605271184956138224657394332801510166415112787306748807796675059918701365820377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13536228791850686373338698272573166919452129199300840785152778178510212183067508538173292933315560367344279195188827750667424308389202943393969313240715689672957197164899991552 rfl
  have hInt13 : (19827430443927703392141851823064766675527116570807552714675181617048174311239211800499118769038108605271184956138224657394332801510166415112787306748807796675059918701365820377 : Int) * 1099511627776 < ((1478501734417 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1208759201417484680135714716786753461707734897100144559074707789078822502837347994298397197566474908541889873463766589193594823721737809614749039285628502327042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G024082P05AtanPositive.lo) = N3.frac (1478501734417) 1099511627776 := root129_rdn_cert (1478501734417 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1478501734419 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (19827430443941113880702737076939411885364292196828880961250194046086648593806499803608287943730553697270261205884967340685528169829519520857033857902719741132929533289655698471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13536228905432888491130451005767307023394707988199668180449841167993790045521800302754410075839926338840665585856489840450199876455843596297024121755893286813317128443444330495 rfl
  have hInt17 : (19827430443941113880702737076939411885364292196828880961250194046086648593806499803608287943730553697270261205884967340685528169829519520857033857902719741132929533289655698471 : Int) * 1099511627776 ≤ (1478501734419 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1208759087835282562343961983592613357765156108201317163777644799595244640383056229717280055042108937045503482796104499410819255655097156711694230770450905186682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G024082P05AtanPositive.hi) = N3.frac (1478501734419) 1099511627776 := root129_rup_cert (1478501734419 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G024082P05AtanValue.lo = N3.frac (1478501734417) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G024082P05AtanValue.hi = N3.frac (1478501734419) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1478501734417 : Int) * 1099511627776 = (1478501734417 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G024082P05AtanPositive.lo) = q11EdgeS003G024082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1478501734419 : Int) * 1099511627776 = (1478501734419 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G024082P05AtanPositive.hi) = q11EdgeS003G024082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G024082P05 : EV := ⟨⟨((-56090985197 : Rat) / 137438953472), ((-448727881573 : Rat) / 1099511627776)⟩, ⟨((909958916967 : Rat) / 2199023255552), ((909958916969 : Rat) / 2199023255552)⟩, ⟨((1478501734417 : Rat) / 1099511627776), ((1478501734419 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G024082P05AtU_exact : edge q11EdgeS003G024082P05U q11EdgeS003G024082Y = q11EdgeS003G024082P05 := by
  refine q11Edge082_exact q11EdgeS003G024082P05U q11EdgeS003G024082Y q11EdgeS003G024082P05LogArgument q11EdgeS003G024082P05AtanArgument q11EdgeS003G024082P05LogValue q11EdgeS003G024082P05AtanValue q11EdgeS003G024082P05
    q11EdgeS003G024082P05LogArgument_exact q11EdgeS003G024082P05AtanArgument_exact q11EdgeS003G024082P05LogValue_exact q11EdgeS003G024082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082P05U = N3.frac (3769694432364757642213) (2557360093284473622500) := rfl
  have hBridge5 : q11EdgeS003G024082Y = N3.frac (346872924970000000) (1022944037313789449) := rfl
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
  have hInt17 : 0 < (2557360093284473622500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2557360093284473622499 rfl
  have hInt18 : (0 : Int) * 2557360093284473622500 ≤ (3769694432364757642213 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3769694432364757642213 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G024082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1022944037313789449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1022944037313789448 rfl
  have hInt22 : (0 : Int) * 1022944037313789449 ≤ (346872924970000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 346872924970000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G024082P05LogValue.lo = N3.frac (909958916967) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G024082P05LogValue.hi = N3.frac (909958916969) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (909958916967 : Int) * (2199023255552 : Int) = (909958916967 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P05LogValue.lo) = N3.frac (909958916967) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (909958916969 : Int) * (2199023255552 : Int) = (909958916969 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P05LogValue.hi) = N3.frac (909958916969) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G024082P05AtanValue.lo = N3.frac (1478501734417) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G024082P05AtanValue.hi = N3.frac (1478501734419) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((909958916967 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1289064338585 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1289064338585) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2557360093284473622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1124738863590637919560924135424000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3769694432364757642213 : Int) * (-1289064338585 : Int) * (1124738863590637919560924135424000 : Int) = (-971875732024766665504624984137721 : Int) * 2557360093284473622500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G024082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P05LogValue.lo) - (1 : Rat))) = N3.frac (-971875732024766665504624984137721) (1124738863590637919560924135424000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8787022371801858746569719808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (346872924970000000 : Int) * (1478501734417 : Int) * (8787022371801858746569719808 : Int) = (4006657978050335216347578125 : Int) * 1022944037313789449 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G024082Y * q11EdgeS003G024082P05AtanValue.lo) = N3.frac (4006657978050335216347578125) (8787022371801858746569719808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1124738863590637919560924135424000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8787022371801858746569719808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1124738863590637919560924135424000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-971875732024766665504624984137721 : Int) * 8787022371801858746569719808 + (4006657978050335216347578125 : Int) * 1124738863590637919560924135424000) * (1124738863590637919560924135424000 : Int) = (-459023510834323757812134984137721 : Int) * 1124738863590637919560924135424000 * 8787022371801858746569719808 := rfl
  have hBridge57 : ((q11EdgeS003G024082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082P05AtanValue.lo)) = N3.frac (-459023510834323757812134984137721) (1124738863590637919560924135424000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((909958916969 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1289064338583 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1289064338583) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2557360093284473622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5623694317953189597804620677120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3769694432364757642213 : Int) * (-1289064338583 : Int) * (5623694317953189597804620677120000 : Int) = (-4859378660116293938658395405404179 : Int) * 2557360093284473622500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G024082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P05LogValue.hi) - (1 : Rat))) = N3.frac (-4859378660116293938658395405404179) (5623694317953189597804620677120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8787022371801858746569719808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (346872924970000000 : Int) * (1478501734419 : Int) * (8787022371801858746569719808 : Int) = (4006657978055755105800234375 : Int) * 1022944037313789449 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G024082Y * q11EdgeS003G024082P05AtanValue.hi) = N3.frac (4006657978055755105800234375) (8787022371801858746569719808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5623694317953189597804620677120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8787022371801858746569719808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5623694317953189597804620677120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4859378660116293938658395405404179 : Int) * 8787022371801858746569719808 + (4006657978055755105800234375 : Int) * 5623694317953189597804620677120000) * (5623694317953189597804620677120000 : Int) = (-2295117554160610670946245405404179 : Int) * 5623694317953189597804620677120000 * 8787022371801858746569719808 := rfl
  have hBridge77 : ((q11EdgeS003G024082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082P05AtanValue.hi)) = N3.frac (-2295117554160610670946245405404179) (5623694317953189597804620677120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1124738863590637919560924135424000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-448727881576 : Int) * 1124738863590637919560924135424000 ≤ (-459023510834323757812134984137721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 322903706819646542559302075285504 rfl
  have hInt80 : (-459023510834323757812134984137721 : Int) * 1099511627776 < ((-448727881576 : Int)+1) * 1124738863590637919560924135424000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 801835156770991377001622060138495 rfl
  have hBridge81 : (rdn ((q11EdgeS003G024082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082P05AtanValue.lo))) = N3.frac (-448727881576) 1099511627776 := root129_rdn_cert (-448727881576 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5623694317953189597804620677120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-448727881573 : Int)-1) * 5623694317953189597804620677120000 < (-2295117554160610670946245405404179 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2470683764938721701185171904004095 rfl
  have hInt84 : (-2295117554160610670946245405404179 : Int) * 1099511627776 ≤ (-448727881573 : Int) * 5623694317953189597804620677120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3153010553014467896619448773115904 rfl
  have hBridge85 : (rup ((q11EdgeS003G024082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082P05AtanValue.hi))) = N3.frac (-448727881573) 1099511627776 := root129_rup_cert (-448727881573 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G024082P05.g.lo = N3.frac (-56090985197) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-448727881576 : Int) * 137438953472 = (-56090985197 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G024082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082P05AtanValue.lo))) = q11EdgeS003G024082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G024082P05.g.hi = N3.frac (-448727881573) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-448727881573 : Int) * 1099511627776 = (-448727881573 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G024082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082P05AtanValue.hi))) = q11EdgeS003G024082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G024082P05.l.lo = N3.frac (909958916967) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (909958916967 : Int) * 2199023255552 = (909958916967 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P05LogValue.lo) = q11EdgeS003G024082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G024082P05.l.hi = N3.frac (909958916969) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (909958916969 : Int) * 2199023255552 = (909958916969 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P05LogValue.hi) = q11EdgeS003G024082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G024082P05.a.lo = N3.frac (1478501734417) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1478501734417 : Int) * 1099511627776 = (1478501734417 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G024082P05AtanValue.lo = q11EdgeS003G024082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G024082P05.a.hi = N3.frac (1478501734419) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1478501734419 : Int) * 1099511627776 = (1478501734419 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G024082P05AtanValue.hi = q11EdgeS003G024082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G024082P05_exact : edge (q11EdgeS003G024082X - pinnedEdge 5) q11EdgeS003G024082Y = q11EdgeS003G024082P05 := by
  rw [q11EdgeS003G024082P05U_exact]
  exact q11EdgeS003G024082P05AtU_exact

end Li2Lean.P0.Q11Data
end
