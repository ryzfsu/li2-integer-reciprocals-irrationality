/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G036.Coordinates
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
def q11EdgeS002G036082F00U : Rat := ((14546039042623685813349 : Rat) / 5040134484344442005000)
def q11EdgeS002G036082F00LogArgument : Rat := ((212639598076286035738323641537088803666595801 : Rat) / 25402955620278014310395841134808420025000000)
def q11EdgeS002G036082F00AtanArgument : Rat := ((692668525839223133969 : Rat) / 48849489950000000000)
theorem q11EdgeS002G036082F00U_exact : q11EdgeS002G036082X + frequencyEdge 0 = q11EdgeS002G036082F00U := by
  have hBridge1 : q11EdgeS002G036082X = N3.frac (12025971800451464810849) (5040134484344442005000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025971800451464810849 : Int) * 2 + (1 : Int) * 5040134484344442005000) * (5040134484344442005000 : Int) = (14546039042623685813349 : Int) * 5040134484344442005000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G036082X + frequencyEdge 0) = N3.frac (14546039042623685813349) (5040134484344442005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G036082F00U = N3.frac (14546039042623685813349) (5040134484344442005000) := rfl
  have hInt9 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14546039042623685813349 : Int) * 5040134484344442005000 = (14546039042623685813349 : Int) * 5040134484344442005000 := rfl
  have hBridge12 : (q11EdgeS002G036082X + frequencyEdge 0) = q11EdgeS002G036082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G036082F00LogArgument_exact : q11EdgeS002G036082F00U ^ 2 + q11EdgeS002G036082Y ^ 2 = q11EdgeS002G036082F00LogArgument := by
  have hBridge1 : q11EdgeS002G036082F00U = N3.frac (14546039042623685813349) (5040134484344442005000) := rfl
  have hInt2 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14546039042623685813349 : Int) * (14546039042623685813349 : Int) * (25402955620278014310395841134808420025000000 : Int) = (211587251829532594146221141537088803666595801 : Int) * 5040134484344442005000 * 5040134484344442005000 := rfl
  have hBridge6 : (q11EdgeS002G036082F00U * q11EdgeS002G036082F00U) = N3.frac (211587251829532594146221141537088803666595801) (25402955620278014310395841134808420025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F00U ^ 2) = (q11EdgeS002G036082F00U * q11EdgeS002G036082F00U) := pow_two q11EdgeS002G036082F00U
  have hBridge8 : (q11EdgeS002G036082F00U ^ 2) = N3.frac (211587251829532594146221141537088803666595801) (25402955620278014310395841134808420025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082Y = N3.frac (205167857790000000) (1008026896868888401) := rfl
  have hInt10 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1016118224811120572415833645392336801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (205167857790000000 : Int) * (205167857790000000 : Int) * (1016118224811120572415833645392336801 : Int) = (42093849870137663684100000000000000 : Int) * 1008026896868888401 * 1008026896868888401 := rfl
  have hBridge14 : (q11EdgeS002G036082Y * q11EdgeS002G036082Y) = N3.frac (42093849870137663684100000000000000) (1016118224811120572415833645392336801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G036082Y ^ 2) = (q11EdgeS002G036082Y * q11EdgeS002G036082Y) := pow_two q11EdgeS002G036082Y
  have hBridge16 : (q11EdgeS002G036082Y ^ 2) = N3.frac (42093849870137663684100000000000000) (1016118224811120572415833645392336801) := hBridge15.trans hBridge14
  have hInt17 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1016118224811120572415833645392336801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((211587251829532594146221141537088803666595801 : Int) * 1016118224811120572415833645392336801 + (42093849870137663684100000000000000 : Int) * 25402955620278014310395841134808420025000000) * (25402955620278014310395841134808420025000000 : Int) = (212639598076286035738323641537088803666595801 : Int) * 25402955620278014310395841134808420025000000 * 1016118224811120572415833645392336801 := rfl
  have hBridge21 : ((q11EdgeS002G036082F00U ^ 2) + (q11EdgeS002G036082Y ^ 2)) = N3.frac (212639598076286035738323641537088803666595801) (25402955620278014310395841134808420025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G036082F00LogArgument = N3.frac (212639598076286035738323641537088803666595801) (25402955620278014310395841134808420025000000) := rfl
  have hInt23 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (212639598076286035738323641537088803666595801 : Int) * 25402955620278014310395841134808420025000000 = (212639598076286035738323641537088803666595801 : Int) * 25402955620278014310395841134808420025000000 := rfl
  have hBridge26 : ((q11EdgeS002G036082F00U ^ 2) + (q11EdgeS002G036082Y ^ 2)) = q11EdgeS002G036082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G036082F00AtanArgument_exact : q11EdgeS002G036082F00U / q11EdgeS002G036082Y = q11EdgeS002G036082F00AtanArgument := by
  have hBridge1 : q11EdgeS002G036082F00U = N3.frac (14546039042623685813349) (5040134484344442005000) := rfl
  have hBridge2 : q11EdgeS002G036082Y = N3.frac (205167857790000000) (1008026896868888401) := rfl
  have hInt3 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48849489950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (205167857790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14546039042623685813349 : Int) * 1008026896868888401 * (48849489950000000000 : Int) = (692668525839223133969 : Int) * 5040134484344442005000 * (205167857790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G036082F00U / q11EdgeS002G036082Y) = N3.frac (692668525839223133969) (48849489950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G036082F00AtanArgument = N3.frac (692668525839223133969) (48849489950000000000) := rfl
  have hInt10 : (48849489950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (48849489950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (692668525839223133969 : Int) * 48849489950000000000 = (692668525839223133969 : Int) * 48849489950000000000 := rfl
  have hBridge13 : (q11EdgeS002G036082F00U / q11EdgeS002G036082Y) = q11EdgeS002G036082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G036082F00LogK : Int := 3
def q11EdgeS002G036082F00LogDown : Rat := ((1150455256591 : Rat) / 1099511627776)
def q11EdgeS002G036082F00LogUp : Rat := ((71903453537 : Rat) / 68719476736)
def q11EdgeS002G036082F00LogY : Rat := ((50943628815 : Rat) / 2249966884367)
theorem q11EdgeS002G036082F00LogK_exact : logRed q11EdgeS002G036082F00LogArgument = q11EdgeS002G036082F00LogK := by
  have hBridge1 : q11EdgeS002G036082F00LogArgument = N3.frac (212639598076286035738323641537088803666595801) (25402955620278014310395841134808420025000000) := rfl
  have hInt2 : (25402955620278014310395841134808420025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3599621291968416496780474394010012749044201 : Int) * 212639598076286035738323641537088803666595801 + (-30131219224742661695101956312054777203400566 : Int) * 25402955620278014310395841134808420025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G036082F00LogArgument.num = (212639598076286035738323641537088803666595801 : Int) ∧ q11EdgeS002G036082F00LogArgument.den = (25402955620278014310395841134808420025000000 : Nat) := N3.canonical hInt2 (3599621291968416496780474394010012749044201) (-30131219224742661695101956312054777203400566) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 212639598076286035738323641537088803666595801 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (212639598076286035738323641537088803666595801 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 212639598076286035738323641537088803666595801 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25402955620278014310395841134808420025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25402955620278014310395841134808420025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25402955620278014310395841134808420025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (203223644962224114483166729078467360200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (212639598076286035738323641537088803666595801 : Int) * 1 * (203223644962224114483166729078467360200000000 : Int) = (212639598076286035738323641537088803666595801 : Int) * 25402955620278014310395841134808420025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS002G036082F00LogArgument / pow2z (3 : Int)) = N3.frac (212639598076286035738323641537088803666595801) (203223644962224114483166729078467360200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (203223644962224114483166729078467360200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203223644962224114483166729078467360199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (212639598076286035738323641537088803666595801 : Int) * 3 ≤ (4 : Int) * 203223644962224114483166729078467360200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 174975785620038350717695991702603029800212597 rfl
  have hBridge42 : (q11EdgeS002G036082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (203223644962224114483166729078467360200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203223644962224114483166729078467360199999999 rfl
  have hInt45 : (2 : Int) * 203223644962224114483166729078467360200000000 ≤ (212639598076286035738323641537088803666595801 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 231471504304409878248637466454331690599787403 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G036082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS002G036082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G036082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 212639598076286035738323641537088803666595801 : Int) - (Nat.log2 25402955620278014310395841134808420025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G036082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS002G036082F00LogDown_exact : rdn (q11EdgeS002G036082F00LogArgument / pow2z q11EdgeS002G036082F00LogK) = q11EdgeS002G036082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G036082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G036082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G036082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082F00LogArgument = N3.frac (212639598076286035738323641537088803666595801) (25402955620278014310395841134808420025000000) := rfl
  have hInt10 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (203223644962224114483166729078467360200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (212639598076286035738323641537088803666595801 : Int) * 1 * (203223644962224114483166729078467360200000000 : Int) = (212639598076286035738323641537088803666595801 : Int) * 25402955620278014310395841134808420025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082F00LogArgument / pow2z q11EdgeS002G036082F00LogK) = N3.frac (212639598076286035738323641537088803666595801) (203223644962224114483166729078467360200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (203223644962224114483166729078467360200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1150455256591 : Int) * 203223644962224114483166729078467360200000000 ≤ (212639598076286035738323641537088803666595801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 117829249442998439746089343813805275956568576 rfl
  have hInt18 : (212639598076286035738323641537088803666595801 : Int) * 1099511627776 < ((1150455256591 : Int)+1) * 203223644962224114483166729078467360200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85394395519225674737077385264662084243431423 rfl
  have hBridge19 : (rdn (q11EdgeS002G036082F00LogArgument / pow2z q11EdgeS002G036082F00LogK)) = N3.frac (1150455256591) 1099511627776 := root129_rdn_cert (1150455256591 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G036082F00LogDown = N3.frac (1150455256591) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1150455256591 : Int) * 1099511627776 = (1150455256591 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G036082F00LogArgument / pow2z q11EdgeS002G036082F00LogK)) = q11EdgeS002G036082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G036082F00LogUp_exact : rup (q11EdgeS002G036082F00LogArgument / pow2z q11EdgeS002G036082F00LogK) = q11EdgeS002G036082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G036082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G036082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G036082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082F00LogArgument = N3.frac (212639598076286035738323641537088803666595801) (25402955620278014310395841134808420025000000) := rfl
  have hInt10 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (203223644962224114483166729078467360200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (212639598076286035738323641537088803666595801 : Int) * 1 * (203223644962224114483166729078467360200000000 : Int) = (212639598076286035738323641537088803666595801 : Int) * 25402955620278014310395841134808420025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082F00LogArgument / pow2z q11EdgeS002G036082F00LogK) = N3.frac (212639598076286035738323641537088803666595801) (203223644962224114483166729078467360200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (203223644962224114483166729078467360200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1150455256592 : Int)-1) * 203223644962224114483166729078467360200000000 < (212639598076286035738323641537088803666595801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117829249442998439746089343813805275956568575 rfl
  have hInt18 : (212639598076286035738323641537088803666595801 : Int) * 1099511627776 ≤ (1150455256592 : Int) * 203223644962224114483166729078467360200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85394395519225674737077385264662084243431424 rfl
  have hBridge19 : (rup (q11EdgeS002G036082F00LogArgument / pow2z q11EdgeS002G036082F00LogK)) = N3.frac (1150455256592) 1099511627776 := root129_rup_cert (1150455256592 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G036082F00LogUp = N3.frac (71903453537) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1150455256592 : Int) * 68719476736 = (71903453537 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G036082F00LogArgument / pow2z q11EdgeS002G036082F00LogK)) = q11EdgeS002G036082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G036082F00LogY_exact : logCoordinate q11EdgeS002G036082F00LogDown = q11EdgeS002G036082F00LogY := by
  have hBridge1 : q11EdgeS002G036082F00LogDown = N3.frac (1150455256591) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1150455256591 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (50943628815 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G036082F00LogDown - (1 : Rat)) = N3.frac (50943628815) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1150455256591 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2249966884367 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G036082F00LogDown + (1 : Rat)) = N3.frac (2249966884367) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2249966884367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2249966884367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (50943628815 : Int) * 1099511627776 * (2249966884367 : Int) = (50943628815 : Int) * 1099511627776 * (2249966884367 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G036082F00LogDown - (1 : Rat)) / (q11EdgeS002G036082F00LogDown + (1 : Rat))) = N3.frac (50943628815) (2249966884367) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G036082F00LogDown = ((q11EdgeS002G036082F00LogDown - (1 : Rat)) / (q11EdgeS002G036082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G036082F00LogDown = N3.frac (50943628815) (2249966884367) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G036082F00LogY = N3.frac (50943628815) (2249966884367) := rfl
  have hInt23 : (2249966884367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2249966884367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50943628815 : Int) * 2249966884367 = (50943628815 : Int) * 2249966884367 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G036082F00LogDown = q11EdgeS002G036082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G036082F00LogH0 : Rat := ((256050847356265582830288667430933798228982692012244846830596801254193380899157499829271107737521214524317499219013065912152348 : Rat) / 256007085891611562190458234677934121343643290004696320065287553711499679142558418885496180715294533258054473946306655334198573)
def q11EdgeS002G036082F00LogH1 : Rat := ((50586350515443933514710584115809975128149886366634311767876782637546920742142969147886996715328841837 : Rat) / 151712368540936648767404376257933149421587460467897814805768374757034259838941971358244570188824871271)
def q11EdgeS002G036082F00LogH2 : Rat := ((9993245294790806040277848937909485903477639476958950940355764742310548693088 : Rat) / 49947929041233614175709301802676858405628132996720268278489123351707894316065)
def q11EdgeS002G036082F00LogH3 : Rat := ((282013822722964160709718683114814501894956366240631 : Rat) / 1973309603825691443382088642008672998636726469493517)
def q11EdgeS002G036082F00LogH4 : Rat := ((55709218068081161123635604 : Rat) / 501172747094066369750078211)
def q11EdgeS002G036082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G036082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G036082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G036082F00LogP1 : Rat := ((2595253316840498304225 : Rat) / 5062350980748145148990689)
def q11EdgeS002G036082F00LogP2 : Rat := ((6735339778571607878971053519605100652850625 : Rat) / 25627397452281707056910242104008740242035408694721)
def q11EdgeS002G036082F00LogP3 : Rat := ((17479912900385712753619976729775428000914154274303890724731390625 : Rat) / 129734880626580816040803381305654177676956189601870826697374346368072452769)
def q11EdgeS002G036082F00LogP4 : Rat := ((45364801932809035853630628529628061126151918211564674412413240375279002588938562890625 : Rat) / 656763500177214929729023273843866447712499828865358505652676947000148310991090785100625844973267841)
def q11EdgeS002G036082F00LogP5 : Rat := ((117733152683934898589926776356415198472969750604829341873826817273795492719474694549421323414778826650390625 : Rat) / 3324767349241708599876080969843300277190172597463588572276461736512982846007252193318132217081747185169538622679307212132449)
def q11EdgeS002G036082F00LogP6 : Rat := ((305547355005070860675541480201307740904260680141424239995226931080018056216024607967639629874901666056192332329651057246337890625 : Rat) / 16831139251193174351314922584925664034613976097758915133564742700194487755067840384483063444884752909733594276624188006144322584271858635387735767361)
theorem q11EdgeS002G036082F00LogH6_exact : hsum (q11EdgeS002G036082F00LogY ^ 2) 6 0 = q11EdgeS002G036082F00LogH6 := by
  have hBridge1 : q11EdgeS002G036082F00LogY = N3.frac (50943628815) (2249966884367) := rfl
  have hInt2 : (2249966884367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2249966884367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5062350980748145148990689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50943628815 : Int) * (50943628815 : Int) * (5062350980748145148990689 : Int) = (2595253316840498304225 : Int) * 2249966884367 * 2249966884367 := rfl
  have hBridge6 : (q11EdgeS002G036082F00LogY * q11EdgeS002G036082F00LogY) = N3.frac (2595253316840498304225) (5062350980748145148990689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F00LogY ^ 2) = (q11EdgeS002G036082F00LogY * q11EdgeS002G036082F00LogY) := pow_two q11EdgeS002G036082F00LogY
  have hBridge8 : (q11EdgeS002G036082F00LogY ^ 2) = N3.frac (2595253316840498304225) (5062350980748145148990689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G036082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G036082F00LogH5_exact : hsum (q11EdgeS002G036082F00LogY ^ 2) 5 1 = q11EdgeS002G036082F00LogH5 := by
  have hBridge1 : q11EdgeS002G036082F00LogY = N3.frac (50943628815) (2249966884367) := rfl
  have hInt2 : (2249966884367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2249966884367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5062350980748145148990689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50943628815 : Int) * (50943628815 : Int) * (5062350980748145148990689 : Int) = (2595253316840498304225 : Int) * 2249966884367 * 2249966884367 := rfl
  have hBridge6 : (q11EdgeS002G036082F00LogY * q11EdgeS002G036082F00LogY) = N3.frac (2595253316840498304225) (5062350980748145148990689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F00LogY ^ 2) = (q11EdgeS002G036082F00LogY * q11EdgeS002G036082F00LogY) := pow_two q11EdgeS002G036082F00LogY
  have hBridge8 : (q11EdgeS002G036082F00LogY ^ 2) = N3.frac (2595253316840498304225) (5062350980748145148990689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5062350980748145148990689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2595253316840498304225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5062350980748145148990689 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G036082F00LogY ^ 2) * q11EdgeS002G036082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G036082F00LogY ^ 2) * q11EdgeS002G036082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G036082F00LogY ^ 2) * q11EdgeS002G036082F00LogH6)) = q11EdgeS002G036082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082F00LogY ^ 2) 5 0 q11EdgeS002G036082F00LogH6 q11EdgeS002G036082F00LogH5 q11EdgeS002G036082F00LogH6_exact hBridge32
theorem q11EdgeS002G036082F00LogH4_exact : hsum (q11EdgeS002G036082F00LogY ^ 2) 4 2 = q11EdgeS002G036082F00LogH4 := by
  have hBridge1 : q11EdgeS002G036082F00LogY = N3.frac (50943628815) (2249966884367) := rfl
  have hInt2 : (2249966884367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2249966884367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5062350980748145148990689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50943628815 : Int) * (50943628815 : Int) * (5062350980748145148990689 : Int) = (2595253316840498304225 : Int) * 2249966884367 * 2249966884367 := rfl
  have hBridge6 : (q11EdgeS002G036082F00LogY * q11EdgeS002G036082F00LogY) = N3.frac (2595253316840498304225) (5062350980748145148990689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F00LogY ^ 2) = (q11EdgeS002G036082F00LogY * q11EdgeS002G036082F00LogY) := pow_two q11EdgeS002G036082F00LogY
  have hBridge8 : (q11EdgeS002G036082F00LogY ^ 2) = N3.frac (2595253316840498304225) (5062350980748145148990689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082F00LogH4 = N3.frac (55709218068081161123635604) (501172747094066369750078211) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5062350980748145148990689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55685860788229596638897579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2595253316840498304225 : Int) * (1 : Int) * (55685860788229596638897579 : Int) = (2595253316840498304225 : Int) * 5062350980748145148990689 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G036082F00LogY ^ 2) * q11EdgeS002G036082F00LogH5) = N3.frac (2595253316840498304225) (55685860788229596638897579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55685860788229596638897579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (501172747094066369750078211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55685860788229596638897579 + (2595253316840498304225 : Int) * 9) * (501172747094066369750078211 : Int) = (55709218068081161123635604 : Int) * 9 * 55685860788229596638897579 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G036082F00LogY ^ 2) * q11EdgeS002G036082F00LogH5)) = N3.frac (55709218068081161123635604) (501172747094066369750078211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (501172747094066369750078211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (501172747094066369750078211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55709218068081161123635604 : Int) * 501172747094066369750078211 = (55709218068081161123635604 : Int) * 501172747094066369750078211 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G036082F00LogY ^ 2) * q11EdgeS002G036082F00LogH5)) = q11EdgeS002G036082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082F00LogY ^ 2) 4 1 q11EdgeS002G036082F00LogH5 q11EdgeS002G036082F00LogH4 q11EdgeS002G036082F00LogH5_exact hBridge32
theorem q11EdgeS002G036082F00LogH3_exact : hsum (q11EdgeS002G036082F00LogY ^ 2) 3 3 = q11EdgeS002G036082F00LogH3 := by
  have hBridge1 : q11EdgeS002G036082F00LogY = N3.frac (50943628815) (2249966884367) := rfl
  have hInt2 : (2249966884367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2249966884367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5062350980748145148990689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50943628815 : Int) * (50943628815 : Int) * (5062350980748145148990689 : Int) = (2595253316840498304225 : Int) * 2249966884367 * 2249966884367 := rfl
  have hBridge6 : (q11EdgeS002G036082F00LogY * q11EdgeS002G036082F00LogY) = N3.frac (2595253316840498304225) (5062350980748145148990689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F00LogY ^ 2) = (q11EdgeS002G036082F00LogY * q11EdgeS002G036082F00LogY) := pow_two q11EdgeS002G036082F00LogY
  have hBridge8 : (q11EdgeS002G036082F00LogY ^ 2) = N3.frac (2595253316840498304225) (5062350980748145148990689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082F00LogH3 = N3.frac (282013822722964160709718683114814501894956366240631) (1973309603825691443382088642008672998636726469493517) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082F00LogH4 = N3.frac (55709218068081161123635604) (501172747094066369750078211) := rfl
  have hInt19 : (5062350980748145148990689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (501172747094066369750078211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (281901371975098777626012663144096142662389495641931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2595253316840498304225 : Int) * (55709218068081161123635604 : Int) * (281901371975098777626012663144096142662389495641931 : Int) = (16064392552197583386574281531194176080981514100 : Int) * 5062350980748145148990689 * 501172747094066369750078211 := rfl
  have hBridge23 : ((q11EdgeS002G036082F00LogY ^ 2) * q11EdgeS002G036082F00LogH4) = N3.frac (16064392552197583386574281531194176080981514100) (281901371975098777626012663144096142662389495641931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (281901371975098777626012663144096142662389495641931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1973309603825691443382088642008672998636726469493517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 281901371975098777626012663144096142662389495641931 + (16064392552197583386574281531194176080981514100 : Int) * 7) * (1973309603825691443382088642008672998636726469493517 : Int) = (282013822722964160709718683114814501894956366240631 : Int) * 7 * 281901371975098777626012663144096142662389495641931 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G036082F00LogY ^ 2) * q11EdgeS002G036082F00LogH4)) = N3.frac (282013822722964160709718683114814501894956366240631) (1973309603825691443382088642008672998636726469493517) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1973309603825691443382088642008672998636726469493517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1973309603825691443382088642008672998636726469493517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (282013822722964160709718683114814501894956366240631 : Int) * 1973309603825691443382088642008672998636726469493517 = (282013822722964160709718683114814501894956366240631 : Int) * 1973309603825691443382088642008672998636726469493517 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G036082F00LogY ^ 2) * q11EdgeS002G036082F00LogH4)) = q11EdgeS002G036082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082F00LogY ^ 2) 3 2 q11EdgeS002G036082F00LogH4 q11EdgeS002G036082F00LogH3 q11EdgeS002G036082F00LogH4_exact hBridge32
theorem q11EdgeS002G036082F00LogH2_exact : hsum (q11EdgeS002G036082F00LogY ^ 2) 2 4 = q11EdgeS002G036082F00LogH2 := by
  have hBridge1 : q11EdgeS002G036082F00LogY = N3.frac (50943628815) (2249966884367) := rfl
  have hInt2 : (2249966884367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2249966884367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5062350980748145148990689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50943628815 : Int) * (50943628815 : Int) * (5062350980748145148990689 : Int) = (2595253316840498304225 : Int) * 2249966884367 * 2249966884367 := rfl
  have hBridge6 : (q11EdgeS002G036082F00LogY * q11EdgeS002G036082F00LogY) = N3.frac (2595253316840498304225) (5062350980748145148990689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F00LogY ^ 2) = (q11EdgeS002G036082F00LogY * q11EdgeS002G036082F00LogY) := pow_two q11EdgeS002G036082F00LogY
  have hBridge8 : (q11EdgeS002G036082F00LogY ^ 2) = N3.frac (2595253316840498304225) (5062350980748145148990689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082F00LogH2 = N3.frac (9993245294790806040277848937909485903477639476958950940355764742310548693088) (49947929041233614175709301802676858405628132996720268278489123351707894316065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082F00LogH3 = N3.frac (282013822722964160709718683114814501894956366240631) (1973309603825691443382088642008672998636726469493517) := rfl
  have hInt19 : (5062350980748145148990689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1973309603825691443382088642008672998636726469493517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9989585808246722835141860360535371681125626599344053655697824670341578863213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2595253316840498304225 : Int) * (282013822722964160709718683114814501894956366240631 : Int) * (9989585808246722835141860360535371681125626599344053655697824670341578863213 : Int) = (731897308816641027197715474822844470402575522979456931588014393793965975 : Int) * 5062350980748145148990689 * 1973309603825691443382088642008672998636726469493517 := rfl
  have hBridge23 : ((q11EdgeS002G036082F00LogY ^ 2) * q11EdgeS002G036082F00LogH3) = N3.frac (731897308816641027197715474822844470402575522979456931588014393793965975) (9989585808246722835141860360535371681125626599344053655697824670341578863213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9989585808246722835141860360535371681125626599344053655697824670341578863213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (49947929041233614175709301802676858405628132996720268278489123351707894316065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9989585808246722835141860360535371681125626599344053655697824670341578863213 + (731897308816641027197715474822844470402575522979456931588014393793965975 : Int) * 5) * (49947929041233614175709301802676858405628132996720268278489123351707894316065 : Int) = (9993245294790806040277848937909485903477639476958950940355764742310548693088 : Int) * 5 * 9989585808246722835141860360535371681125626599344053655697824670341578863213 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G036082F00LogY ^ 2) * q11EdgeS002G036082F00LogH3)) = N3.frac (9993245294790806040277848937909485903477639476958950940355764742310548693088) (49947929041233614175709301802676858405628132996720268278489123351707894316065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (49947929041233614175709301802676858405628132996720268278489123351707894316065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49947929041233614175709301802676858405628132996720268278489123351707894316065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9993245294790806040277848937909485903477639476958950940355764742310548693088 : Int) * 49947929041233614175709301802676858405628132996720268278489123351707894316065 = (9993245294790806040277848937909485903477639476958950940355764742310548693088 : Int) * 49947929041233614175709301802676858405628132996720268278489123351707894316065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G036082F00LogY ^ 2) * q11EdgeS002G036082F00LogH3)) = q11EdgeS002G036082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082F00LogY ^ 2) 2 3 q11EdgeS002G036082F00LogH3 q11EdgeS002G036082F00LogH2 q11EdgeS002G036082F00LogH3_exact hBridge32
theorem q11EdgeS002G036082F00LogH1_exact : hsum (q11EdgeS002G036082F00LogY ^ 2) 1 5 = q11EdgeS002G036082F00LogH1 := by
  have hBridge1 : q11EdgeS002G036082F00LogY = N3.frac (50943628815) (2249966884367) := rfl
  have hInt2 : (2249966884367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2249966884367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5062350980748145148990689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50943628815 : Int) * (50943628815 : Int) * (5062350980748145148990689 : Int) = (2595253316840498304225 : Int) * 2249966884367 * 2249966884367 := rfl
  have hBridge6 : (q11EdgeS002G036082F00LogY * q11EdgeS002G036082F00LogY) = N3.frac (2595253316840498304225) (5062350980748145148990689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F00LogY ^ 2) = (q11EdgeS002G036082F00LogY * q11EdgeS002G036082F00LogY) := pow_two q11EdgeS002G036082F00LogY
  have hBridge8 : (q11EdgeS002G036082F00LogY ^ 2) = N3.frac (2595253316840498304225) (5062350980748145148990689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082F00LogH1 = N3.frac (50586350515443933514710584115809975128149886366634311767876782637546920742142969147886996715328841837) (151712368540936648767404376257933149421587460467897814805768374757034259838941971358244570188824871271) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082F00LogH2 = N3.frac (9993245294790806040277848937909485903477639476958950940355764742310548693088) (49947929041233614175709301802676858405628132996720268278489123351707894316065) := rfl
  have hInt19 : (5062350980748145148990689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49947929041233614175709301802676858405628132996720268278489123351707894316065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50570789513645549589134792085977716473862486822632604935256124919011419946313990452748190062941623757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2595253316840498304225 : Int) * (9993245294790806040277848937909485903477639476958950940355764742310548693088 : Int) * (50570789513645549589134792085977716473862486822632604935256124919011419946313990452748190062941623757 : Int) = (5187000599461308525264009944086218095799848000568944206885906178500265276326231712935550795739360 : Int) * 5062350980748145148990689 * 49947929041233614175709301802676858405628132996720268278489123351707894316065 := rfl
  have hBridge23 : ((q11EdgeS002G036082F00LogY ^ 2) * q11EdgeS002G036082F00LogH2) = N3.frac (5187000599461308525264009944086218095799848000568944206885906178500265276326231712935550795739360) (50570789513645549589134792085977716473862486822632604935256124919011419946313990452748190062941623757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50570789513645549589134792085977716473862486822632604935256124919011419946313990452748190062941623757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (151712368540936648767404376257933149421587460467897814805768374757034259838941971358244570188824871271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50570789513645549589134792085977716473862486822632604935256124919011419946313990452748190062941623757 + (5187000599461308525264009944086218095799848000568944206885906178500265276326231712935550795739360 : Int) * 3) * (151712368540936648767404376257933149421587460467897814805768374757034259838941971358244570188824871271 : Int) = (50586350515443933514710584115809975128149886366634311767876782637546920742142969147886996715328841837 : Int) * 3 * 50570789513645549589134792085977716473862486822632604935256124919011419946313990452748190062941623757 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G036082F00LogY ^ 2) * q11EdgeS002G036082F00LogH2)) = N3.frac (50586350515443933514710584115809975128149886366634311767876782637546920742142969147886996715328841837) (151712368540936648767404376257933149421587460467897814805768374757034259838941971358244570188824871271) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (151712368540936648767404376257933149421587460467897814805768374757034259838941971358244570188824871271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (151712368540936648767404376257933149421587460467897814805768374757034259838941971358244570188824871271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50586350515443933514710584115809975128149886366634311767876782637546920742142969147886996715328841837 : Int) * 151712368540936648767404376257933149421587460467897814805768374757034259838941971358244570188824871271 = (50586350515443933514710584115809975128149886366634311767876782637546920742142969147886996715328841837 : Int) * 151712368540936648767404376257933149421587460467897814805768374757034259838941971358244570188824871271 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G036082F00LogY ^ 2) * q11EdgeS002G036082F00LogH2)) = q11EdgeS002G036082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082F00LogY ^ 2) 1 4 q11EdgeS002G036082F00LogH2 q11EdgeS002G036082F00LogH1 q11EdgeS002G036082F00LogH2_exact hBridge32
theorem q11EdgeS002G036082F00LogH0_exact : hsum (q11EdgeS002G036082F00LogY ^ 2) 0 6 = q11EdgeS002G036082F00LogH0 := by
  have hBridge1 : q11EdgeS002G036082F00LogY = N3.frac (50943628815) (2249966884367) := rfl
  have hInt2 : (2249966884367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2249966884367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5062350980748145148990689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50943628815 : Int) * (50943628815 : Int) * (5062350980748145148990689 : Int) = (2595253316840498304225 : Int) * 2249966884367 * 2249966884367 := rfl
  have hBridge6 : (q11EdgeS002G036082F00LogY * q11EdgeS002G036082F00LogY) = N3.frac (2595253316840498304225) (5062350980748145148990689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F00LogY ^ 2) = (q11EdgeS002G036082F00LogY * q11EdgeS002G036082F00LogY) := pow_two q11EdgeS002G036082F00LogY
  have hBridge8 : (q11EdgeS002G036082F00LogY ^ 2) = N3.frac (2595253316840498304225) (5062350980748145148990689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082F00LogH0 = N3.frac (256050847356265582830288667430933798228982692012244846830596801254193380899157499829271107737521214524317499219013065912152348) (256007085891611562190458234677934121343643290004696320065287553711499679142558418885496180715294533258054473946306655334198573) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082F00LogH1 = N3.frac (50586350515443933514710584115809975128149886366634311767876782637546920742142969147886996715328841837) (151712368540936648767404376257933149421587460467897814805768374757034259838941971358244570188824871271) := rfl
  have hInt19 : (5062350980748145148990689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (151712368540936648767404376257933149421587460467897814805768374757034259838941971358244570188824871271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (256007085891611562190458234677934121343643290004696320065287553711499679142558418885496180715294533258054473946306655334198573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2595253316840498304225 : Int) * (50586350515443933514710584115809975128149886366634311767876782637546920742142969147886996715328841837 : Int) * (256007085891611562190458234677934121343643290004696320065287553711499679142558418885496180715294533258054473946306655334198573 : Int) = (43761464654020639830432752999676885339402007548526765309247542693701756599080943774927022226681266263025272706410577953775 : Int) * 5062350980748145148990689 * 151712368540936648767404376257933149421587460467897814805768374757034259838941971358244570188824871271 := rfl
  have hBridge23 : ((q11EdgeS002G036082F00LogY ^ 2) * q11EdgeS002G036082F00LogH1) = N3.frac (43761464654020639830432752999676885339402007548526765309247542693701756599080943774927022226681266263025272706410577953775) (256007085891611562190458234677934121343643290004696320065287553711499679142558418885496180715294533258054473946306655334198573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (256007085891611562190458234677934121343643290004696320065287553711499679142558418885496180715294533258054473946306655334198573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (256007085891611562190458234677934121343643290004696320065287553711499679142558418885496180715294533258054473946306655334198573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 256007085891611562190458234677934121343643290004696320065287553711499679142558418885496180715294533258054473946306655334198573 + (43761464654020639830432752999676885339402007548526765309247542693701756599080943774927022226681266263025272706410577953775 : Int) * 1) * (256007085891611562190458234677934121343643290004696320065287553711499679142558418885496180715294533258054473946306655334198573 : Int) = (256050847356265582830288667430933798228982692012244846830596801254193380899157499829271107737521214524317499219013065912152348 : Int) * 1 * 256007085891611562190458234677934121343643290004696320065287553711499679142558418885496180715294533258054473946306655334198573 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G036082F00LogY ^ 2) * q11EdgeS002G036082F00LogH1)) = N3.frac (256050847356265582830288667430933798228982692012244846830596801254193380899157499829271107737521214524317499219013065912152348) (256007085891611562190458234677934121343643290004696320065287553711499679142558418885496180715294533258054473946306655334198573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (256007085891611562190458234677934121343643290004696320065287553711499679142558418885496180715294533258054473946306655334198573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (256007085891611562190458234677934121343643290004696320065287553711499679142558418885496180715294533258054473946306655334198573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (256050847356265582830288667430933798228982692012244846830596801254193380899157499829271107737521214524317499219013065912152348 : Int) * 256007085891611562190458234677934121343643290004696320065287553711499679142558418885496180715294533258054473946306655334198573 = (256050847356265582830288667430933798228982692012244846830596801254193380899157499829271107737521214524317499219013065912152348 : Int) * 256007085891611562190458234677934121343643290004696320065287553711499679142558418885496180715294533258054473946306655334198573 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G036082F00LogY ^ 2) * q11EdgeS002G036082F00LogH1)) = q11EdgeS002G036082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082F00LogY ^ 2) 0 5 q11EdgeS002G036082F00LogH1 q11EdgeS002G036082F00LogH0 q11EdgeS002G036082F00LogH1_exact hBridge32
theorem q11EdgeS002G036082F00LogP0_exact : (q11EdgeS002G036082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G036082F00LogP0 := by
  have hBridge1 : q11EdgeS002G036082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G036082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G036082F00LogP1_exact : (q11EdgeS002G036082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G036082F00LogP1 := by
  have hBridge1 : q11EdgeS002G036082F00LogP1 = N3.frac (2595253316840498304225) (5062350980748145148990689) := rfl
  have hBridge2 : q11EdgeS002G036082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G036082F00LogY = N3.frac (50943628815) (2249966884367) := rfl
  have hInt4 : (2249966884367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2249966884367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5062350980748145148990689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (50943628815 : Int) * (50943628815 : Int) * (5062350980748145148990689 : Int) = (2595253316840498304225 : Int) * 2249966884367 * 2249966884367 := rfl
  have hBridge8 : (q11EdgeS002G036082F00LogY * q11EdgeS002G036082F00LogY) = N3.frac (2595253316840498304225) (5062350980748145148990689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082F00LogY ^ 2) = (q11EdgeS002G036082F00LogY * q11EdgeS002G036082F00LogY) := pow_two q11EdgeS002G036082F00LogY
  have hBridge10 : (q11EdgeS002G036082F00LogY ^ 2) = N3.frac (2595253316840498304225) (5062350980748145148990689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5062350980748145148990689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5062350980748145148990689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2595253316840498304225 : Int) * (5062350980748145148990689 : Int) = (2595253316840498304225 : Int) * 1 * 5062350980748145148990689 := rfl
  have hBridge15 : (q11EdgeS002G036082F00LogP0 * (q11EdgeS002G036082F00LogY ^ 2)) = N3.frac (2595253316840498304225) (5062350980748145148990689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5062350980748145148990689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5062350980748145148990689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2595253316840498304225 : Int) * 5062350980748145148990689 = (2595253316840498304225 : Int) * 5062350980748145148990689 := rfl
  have hBridge19 : (q11EdgeS002G036082F00LogP0 * (q11EdgeS002G036082F00LogY ^ 2)) = q11EdgeS002G036082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082F00LogY ^ 2) 0 q11EdgeS002G036082F00LogP0 q11EdgeS002G036082F00LogP1 q11EdgeS002G036082F00LogP0_exact hBridge19
theorem q11EdgeS002G036082F00LogP2_exact : (q11EdgeS002G036082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G036082F00LogP2 := by
  have hBridge1 : q11EdgeS002G036082F00LogP2 = N3.frac (6735339778571607878971053519605100652850625) (25627397452281707056910242104008740242035408694721) := rfl
  have hBridge2 : q11EdgeS002G036082F00LogP1 = N3.frac (2595253316840498304225) (5062350980748145148990689) := rfl
  have hBridge3 : q11EdgeS002G036082F00LogY = N3.frac (50943628815) (2249966884367) := rfl
  have hInt4 : (2249966884367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2249966884367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5062350980748145148990689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (50943628815 : Int) * (50943628815 : Int) * (5062350980748145148990689 : Int) = (2595253316840498304225 : Int) * 2249966884367 * 2249966884367 := rfl
  have hBridge8 : (q11EdgeS002G036082F00LogY * q11EdgeS002G036082F00LogY) = N3.frac (2595253316840498304225) (5062350980748145148990689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082F00LogY ^ 2) = (q11EdgeS002G036082F00LogY * q11EdgeS002G036082F00LogY) := pow_two q11EdgeS002G036082F00LogY
  have hBridge10 : (q11EdgeS002G036082F00LogY ^ 2) = N3.frac (2595253316840498304225) (5062350980748145148990689) := hBridge9.trans hBridge8
  have hInt11 : (5062350980748145148990689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5062350980748145148990689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25627397452281707056910242104008740242035408694721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2595253316840498304225 : Int) * (2595253316840498304225 : Int) * (25627397452281707056910242104008740242035408694721 : Int) = (6735339778571607878971053519605100652850625 : Int) * 5062350980748145148990689 * 5062350980748145148990689 := rfl
  have hBridge15 : (q11EdgeS002G036082F00LogP1 * (q11EdgeS002G036082F00LogY ^ 2)) = N3.frac (6735339778571607878971053519605100652850625) (25627397452281707056910242104008740242035408694721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25627397452281707056910242104008740242035408694721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25627397452281707056910242104008740242035408694721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6735339778571607878971053519605100652850625 : Int) * 25627397452281707056910242104008740242035408694721 = (6735339778571607878971053519605100652850625 : Int) * 25627397452281707056910242104008740242035408694721 := rfl
  have hBridge19 : (q11EdgeS002G036082F00LogP1 * (q11EdgeS002G036082F00LogY ^ 2)) = q11EdgeS002G036082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082F00LogY ^ 2) 1 q11EdgeS002G036082F00LogP1 q11EdgeS002G036082F00LogP2 q11EdgeS002G036082F00LogP1_exact hBridge19
theorem q11EdgeS002G036082F00LogP3_exact : (q11EdgeS002G036082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G036082F00LogP3 := by
  have hBridge1 : q11EdgeS002G036082F00LogP3 = N3.frac (17479912900385712753619976729775428000914154274303890724731390625) (129734880626580816040803381305654177676956189601870826697374346368072452769) := rfl
  have hBridge2 : q11EdgeS002G036082F00LogP2 = N3.frac (6735339778571607878971053519605100652850625) (25627397452281707056910242104008740242035408694721) := rfl
  have hBridge3 : q11EdgeS002G036082F00LogY = N3.frac (50943628815) (2249966884367) := rfl
  have hInt4 : (2249966884367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2249966884367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5062350980748145148990689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (50943628815 : Int) * (50943628815 : Int) * (5062350980748145148990689 : Int) = (2595253316840498304225 : Int) * 2249966884367 * 2249966884367 := rfl
  have hBridge8 : (q11EdgeS002G036082F00LogY * q11EdgeS002G036082F00LogY) = N3.frac (2595253316840498304225) (5062350980748145148990689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082F00LogY ^ 2) = (q11EdgeS002G036082F00LogY * q11EdgeS002G036082F00LogY) := pow_two q11EdgeS002G036082F00LogY
  have hBridge10 : (q11EdgeS002G036082F00LogY ^ 2) = N3.frac (2595253316840498304225) (5062350980748145148990689) := hBridge9.trans hBridge8
  have hInt11 : (25627397452281707056910242104008740242035408694721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5062350980748145148990689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (129734880626580816040803381305654177676956189601870826697374346368072452769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6735339778571607878971053519605100652850625 : Int) * (2595253316840498304225 : Int) * (129734880626580816040803381305654177676956189601870826697374346368072452769 : Int) = (17479912900385712753619976729775428000914154274303890724731390625 : Int) * 25627397452281707056910242104008740242035408694721 * 5062350980748145148990689 := rfl
  have hBridge15 : (q11EdgeS002G036082F00LogP2 * (q11EdgeS002G036082F00LogY ^ 2)) = N3.frac (17479912900385712753619976729775428000914154274303890724731390625) (129734880626580816040803381305654177676956189601870826697374346368072452769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (129734880626580816040803381305654177676956189601870826697374346368072452769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (129734880626580816040803381305654177676956189601870826697374346368072452769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17479912900385712753619976729775428000914154274303890724731390625 : Int) * 129734880626580816040803381305654177676956189601870826697374346368072452769 = (17479912900385712753619976729775428000914154274303890724731390625 : Int) * 129734880626580816040803381305654177676956189601870826697374346368072452769 := rfl
  have hBridge19 : (q11EdgeS002G036082F00LogP2 * (q11EdgeS002G036082F00LogY ^ 2)) = q11EdgeS002G036082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082F00LogY ^ 2) 2 q11EdgeS002G036082F00LogP2 q11EdgeS002G036082F00LogP3 q11EdgeS002G036082F00LogP2_exact hBridge19
theorem q11EdgeS002G036082F00LogP4_exact : (q11EdgeS002G036082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G036082F00LogP4 := by
  have hBridge1 : q11EdgeS002G036082F00LogP4 = N3.frac (45364801932809035853630628529628061126151918211564674412413240375279002588938562890625) (656763500177214929729023273843866447712499828865358505652676947000148310991090785100625844973267841) := rfl
  have hBridge2 : q11EdgeS002G036082F00LogP3 = N3.frac (17479912900385712753619976729775428000914154274303890724731390625) (129734880626580816040803381305654177676956189601870826697374346368072452769) := rfl
  have hBridge3 : q11EdgeS002G036082F00LogY = N3.frac (50943628815) (2249966884367) := rfl
  have hInt4 : (2249966884367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2249966884367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5062350980748145148990689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (50943628815 : Int) * (50943628815 : Int) * (5062350980748145148990689 : Int) = (2595253316840498304225 : Int) * 2249966884367 * 2249966884367 := rfl
  have hBridge8 : (q11EdgeS002G036082F00LogY * q11EdgeS002G036082F00LogY) = N3.frac (2595253316840498304225) (5062350980748145148990689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082F00LogY ^ 2) = (q11EdgeS002G036082F00LogY * q11EdgeS002G036082F00LogY) := pow_two q11EdgeS002G036082F00LogY
  have hBridge10 : (q11EdgeS002G036082F00LogY ^ 2) = N3.frac (2595253316840498304225) (5062350980748145148990689) := hBridge9.trans hBridge8
  have hInt11 : (129734880626580816040803381305654177676956189601870826697374346368072452769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5062350980748145148990689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (656763500177214929729023273843866447712499828865358505652676947000148310991090785100625844973267841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17479912900385712753619976729775428000914154274303890724731390625 : Int) * (2595253316840498304225 : Int) * (656763500177214929729023273843866447712499828865358505652676947000148310991090785100625844973267841 : Int) = (45364801932809035853630628529628061126151918211564674412413240375279002588938562890625 : Int) * 129734880626580816040803381305654177676956189601870826697374346368072452769 * 5062350980748145148990689 := rfl
  have hBridge15 : (q11EdgeS002G036082F00LogP3 * (q11EdgeS002G036082F00LogY ^ 2)) = N3.frac (45364801932809035853630628529628061126151918211564674412413240375279002588938562890625) (656763500177214929729023273843866447712499828865358505652676947000148310991090785100625844973267841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (656763500177214929729023273843866447712499828865358505652676947000148310991090785100625844973267841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (656763500177214929729023273843866447712499828865358505652676947000148310991090785100625844973267841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (45364801932809035853630628529628061126151918211564674412413240375279002588938562890625 : Int) * 656763500177214929729023273843866447712499828865358505652676947000148310991090785100625844973267841 = (45364801932809035853630628529628061126151918211564674412413240375279002588938562890625 : Int) * 656763500177214929729023273843866447712499828865358505652676947000148310991090785100625844973267841 := rfl
  have hBridge19 : (q11EdgeS002G036082F00LogP3 * (q11EdgeS002G036082F00LogY ^ 2)) = q11EdgeS002G036082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082F00LogY ^ 2) 3 q11EdgeS002G036082F00LogP3 q11EdgeS002G036082F00LogP4 q11EdgeS002G036082F00LogP3_exact hBridge19
theorem q11EdgeS002G036082F00LogP5_exact : (q11EdgeS002G036082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G036082F00LogP5 := by
  have hBridge1 : q11EdgeS002G036082F00LogP5 = N3.frac (117733152683934898589926776356415198472969750604829341873826817273795492719474694549421323414778826650390625) (3324767349241708599876080969843300277190172597463588572276461736512982846007252193318132217081747185169538622679307212132449) := rfl
  have hBridge2 : q11EdgeS002G036082F00LogP4 = N3.frac (45364801932809035853630628529628061126151918211564674412413240375279002588938562890625) (656763500177214929729023273843866447712499828865358505652676947000148310991090785100625844973267841) := rfl
  have hBridge3 : q11EdgeS002G036082F00LogY = N3.frac (50943628815) (2249966884367) := rfl
  have hInt4 : (2249966884367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2249966884367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5062350980748145148990689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (50943628815 : Int) * (50943628815 : Int) * (5062350980748145148990689 : Int) = (2595253316840498304225 : Int) * 2249966884367 * 2249966884367 := rfl
  have hBridge8 : (q11EdgeS002G036082F00LogY * q11EdgeS002G036082F00LogY) = N3.frac (2595253316840498304225) (5062350980748145148990689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082F00LogY ^ 2) = (q11EdgeS002G036082F00LogY * q11EdgeS002G036082F00LogY) := pow_two q11EdgeS002G036082F00LogY
  have hBridge10 : (q11EdgeS002G036082F00LogY ^ 2) = N3.frac (2595253316840498304225) (5062350980748145148990689) := hBridge9.trans hBridge8
  have hInt11 : (656763500177214929729023273843866447712499828865358505652676947000148310991090785100625844973267841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5062350980748145148990689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3324767349241708599876080969843300277190172597463588572276461736512982846007252193318132217081747185169538622679307212132449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (45364801932809035853630628529628061126151918211564674412413240375279002588938562890625 : Int) * (2595253316840498304225 : Int) * (3324767349241708599876080969843300277190172597463588572276461736512982846007252193318132217081747185169538622679307212132449 : Int) = (117733152683934898589926776356415198472969750604829341873826817273795492719474694549421323414778826650390625 : Int) * 656763500177214929729023273843866447712499828865358505652676947000148310991090785100625844973267841 * 5062350980748145148990689 := rfl
  have hBridge15 : (q11EdgeS002G036082F00LogP4 * (q11EdgeS002G036082F00LogY ^ 2)) = N3.frac (117733152683934898589926776356415198472969750604829341873826817273795492719474694549421323414778826650390625) (3324767349241708599876080969843300277190172597463588572276461736512982846007252193318132217081747185169538622679307212132449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3324767349241708599876080969843300277190172597463588572276461736512982846007252193318132217081747185169538622679307212132449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3324767349241708599876080969843300277190172597463588572276461736512982846007252193318132217081747185169538622679307212132449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (117733152683934898589926776356415198472969750604829341873826817273795492719474694549421323414778826650390625 : Int) * 3324767349241708599876080969843300277190172597463588572276461736512982846007252193318132217081747185169538622679307212132449 = (117733152683934898589926776356415198472969750604829341873826817273795492719474694549421323414778826650390625 : Int) * 3324767349241708599876080969843300277190172597463588572276461736512982846007252193318132217081747185169538622679307212132449 := rfl
  have hBridge19 : (q11EdgeS002G036082F00LogP4 * (q11EdgeS002G036082F00LogY ^ 2)) = q11EdgeS002G036082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082F00LogY ^ 2) 4 q11EdgeS002G036082F00LogP4 q11EdgeS002G036082F00LogP5 q11EdgeS002G036082F00LogP4_exact hBridge19
theorem q11EdgeS002G036082F00LogP6_exact : (q11EdgeS002G036082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G036082F00LogP6 := by
  have hBridge1 : q11EdgeS002G036082F00LogP6 = N3.frac (305547355005070860675541480201307740904260680141424239995226931080018056216024607967639629874901666056192332329651057246337890625) (16831139251193174351314922584925664034613976097758915133564742700194487755067840384483063444884752909733594276624188006144322584271858635387735767361) := rfl
  have hBridge2 : q11EdgeS002G036082F00LogP5 = N3.frac (117733152683934898589926776356415198472969750604829341873826817273795492719474694549421323414778826650390625) (3324767349241708599876080969843300277190172597463588572276461736512982846007252193318132217081747185169538622679307212132449) := rfl
  have hBridge3 : q11EdgeS002G036082F00LogY = N3.frac (50943628815) (2249966884367) := rfl
  have hInt4 : (2249966884367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2249966884367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5062350980748145148990689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (50943628815 : Int) * (50943628815 : Int) * (5062350980748145148990689 : Int) = (2595253316840498304225 : Int) * 2249966884367 * 2249966884367 := rfl
  have hBridge8 : (q11EdgeS002G036082F00LogY * q11EdgeS002G036082F00LogY) = N3.frac (2595253316840498304225) (5062350980748145148990689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082F00LogY ^ 2) = (q11EdgeS002G036082F00LogY * q11EdgeS002G036082F00LogY) := pow_two q11EdgeS002G036082F00LogY
  have hBridge10 : (q11EdgeS002G036082F00LogY ^ 2) = N3.frac (2595253316840498304225) (5062350980748145148990689) := hBridge9.trans hBridge8
  have hInt11 : (3324767349241708599876080969843300277190172597463588572276461736512982846007252193318132217081747185169538622679307212132449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5062350980748145148990689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16831139251193174351314922584925664034613976097758915133564742700194487755067840384483063444884752909733594276624188006144322584271858635387735767361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (117733152683934898589926776356415198472969750604829341873826817273795492719474694549421323414778826650390625 : Int) * (2595253316840498304225 : Int) * (16831139251193174351314922584925664034613976097758915133564742700194487755067840384483063444884752909733594276624188006144322584271858635387735767361 : Int) = (305547355005070860675541480201307740904260680141424239995226931080018056216024607967639629874901666056192332329651057246337890625 : Int) * 3324767349241708599876080969843300277190172597463588572276461736512982846007252193318132217081747185169538622679307212132449 * 5062350980748145148990689 := rfl
  have hBridge15 : (q11EdgeS002G036082F00LogP5 * (q11EdgeS002G036082F00LogY ^ 2)) = N3.frac (305547355005070860675541480201307740904260680141424239995226931080018056216024607967639629874901666056192332329651057246337890625) (16831139251193174351314922584925664034613976097758915133564742700194487755067840384483063444884752909733594276624188006144322584271858635387735767361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16831139251193174351314922584925664034613976097758915133564742700194487755067840384483063444884752909733594276624188006144322584271858635387735767361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16831139251193174351314922584925664034613976097758915133564742700194487755067840384483063444884752909733594276624188006144322584271858635387735767361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (305547355005070860675541480201307740904260680141424239995226931080018056216024607967639629874901666056192332329651057246337890625 : Int) * 16831139251193174351314922584925664034613976097758915133564742700194487755067840384483063444884752909733594276624188006144322584271858635387735767361 = (305547355005070860675541480201307740904260680141424239995226931080018056216024607967639629874901666056192332329651057246337890625 : Int) * 16831139251193174351314922584925664034613976097758915133564742700194487755067840384483063444884752909733594276624188006144322584271858635387735767361 := rfl
  have hBridge19 : (q11EdgeS002G036082F00LogP5 * (q11EdgeS002G036082F00LogY ^ 2)) = q11EdgeS002G036082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082F00LogY ^ 2) 5 q11EdgeS002G036082F00LogP5 q11EdgeS002G036082F00LogP6 q11EdgeS002G036082F00LogP5_exact hBridge19
def q11EdgeS002G036082F00LogPositive : QI := ⟨((584042207833 : Rat) / 274877906944), ((1168084415667 : Rat) / 549755813888)⟩
theorem q11EdgeS002G036082F00LogPositive_exact : logPos q11EdgeS002G036082F00LogArgument q11EdgeS002G036082F00LogK = q11EdgeS002G036082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G036082F00LogArgument q11EdgeS002G036082F00LogK q11EdgeS002G036082F00LogDown q11EdgeS002G036082F00LogUp q11EdgeS002G036082F00LogY q11EdgeS002G036082F00LogH0 q11EdgeS002G036082F00LogP6 q11EdgeS002G036082F00LogPositive
    q11EdgeS002G036082F00LogDown_exact q11EdgeS002G036082F00LogUp_exact q11EdgeS002G036082F00LogY_exact q11EdgeS002G036082F00LogH0_exact q11EdgeS002G036082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082F00LogDown = N3.frac (1150455256591) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G036082F00LogUp = N3.frac (71903453537) (68719476736) := rfl
  have hBridge6 : q11EdgeS002G036082F00LogY = N3.frac (50943628815) (2249966884367) := rfl
  have hBridge7 : q11EdgeS002G036082F00LogH0 = N3.frac (256050847356265582830288667430933798228982692012244846830596801254193380899157499829271107737521214524317499219013065912152348) (256007085891611562190458234677934121343643290004696320065287553711499679142558418885496180715294533258054473946306655334198573) := rfl
  have hBridge8 : q11EdgeS002G036082F00LogP6 = N3.frac (305547355005070860675541480201307740904260680141424239995226931080018056216024607967639629874901666056192332329651057246337890625) (16831139251193174351314922584925664034613976097758915133564742700194487755067840384483063444884752909733594276624188006144322584271858635387735767361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1150455256591 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1150455256590 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G036082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2249966884367 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2249966884366 rfl
  have hInt15 : (0 : Int) * 2249966884367 ≤ (50943628815 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50943628815 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G036082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2249966884367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (256007085891611562190458234677934121343643290004696320065287553711499679142558418885496180715294533258054473946306655334198573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (576007465419424228842258972134350350683636808952492012055285263252206100259502339773085534248869230459372286352936760549043284437707408291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (50943628815 : Int) * (256050847356265582830288667430933798228982692012244846830596801254193380899157499829271107737521214524317499219013065912152348 : Int) * (576007465419424228842258972134350350683636808952492012055285263252206100259502339773085534248869230459372286352936760549043284437707408291 : Int) = (13044159325483817916265863012902471065815398636931266911834452628019954058756590617525813184584155200914817471422454020463818614242707620 : Int) * 2249966884367 * 256007085891611562190458234677934121343643290004696320065287553711499679142558418885496180715294533258054473946306655334198573 := rfl
  have hBridge21 : (q11EdgeS002G036082F00LogY * q11EdgeS002G036082F00LogH0) = N3.frac (13044159325483817916265863012902471065815398636931266911834452628019954058756590617525813184584155200914817471422454020463818614242707620) (576007465419424228842258972134350350683636808952492012055285263252206100259502339773085534248869230459372286352936760549043284437707408291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (576007465419424228842258972134350350683636808952492012055285263252206100259502339773085534248869230459372286352936760549043284437707408291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (576007465419424228842258972134350350683636808952492012055285263252206100259502339773085534248869230459372286352936760549043284437707408291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (13044159325483817916265863012902471065815398636931266911834452628019954058756590617525813184584155200914817471422454020463818614242707620 : Int) * (576007465419424228842258972134350350683636808952492012055285263252206100259502339773085534248869230459372286352936760549043284437707408291 : Int) = (26088318650967635832531726025804942131630797273862533823668905256039908117513181235051626369168310401829634942844908040927637228485415240 : Int) * 1 * 576007465419424228842258972134350350683636808952492012055285263252206100259502339773085534248869230459372286352936760549043284437707408291 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G036082F00LogY * q11EdgeS002G036082F00LogH0)) = N3.frac (26088318650967635832531726025804942131630797273862533823668905256039908117513181235051626369168310401829634942844908040927637228485415240) (576007465419424228842258972134350350683636808952492012055285263252206100259502339773085534248869230459372286352936760549043284437707408291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2249966884367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (16831139251193174351314922584925664034613976097758915133564742700194487755067840384483063444884752909733594276624188006144322584271858635387735767361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (37869505941354227882484652658038998268258994644228434894164629799436598379217521044594617630966937527695932702568587426735791337479947571179608095491877099745487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50943628815 : Int) * (305547355005070860675541480201307740904260680141424239995226931080018056216024607967639629874901666056192332329651057246337890625 : Int) * (37869505941354227882484652658038998268258994644228434894164629799436598379217521044594617630966937527695932702568587426735791337479947571179608095491877099745487 : Int) = (15565691038783362369027365316511093030212848541124158187760318148632026919366961083209324836030975360191747110450867678829753518070068359375 : Int) * 2249966884367 * 16831139251193174351314922584925664034613976097758915133564742700194487755067840384483063444884752909733594276624188006144322584271858635387735767361 := rfl
  have hBridge31 : (q11EdgeS002G036082F00LogY * q11EdgeS002G036082F00LogP6) = N3.frac (15565691038783362369027365316511093030212848541124158187760318148632026919366961083209324836030975360191747110450867678829753518070068359375) (37869505941354227882484652658038998268258994644228434894164629799436598379217521044594617630966937527695932702568587426735791337479947571179608095491877099745487) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2249966884367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2249966884367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5062350980748145148990689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (50943628815 : Int) * (50943628815 : Int) * (5062350980748145148990689 : Int) = (2595253316840498304225 : Int) * 2249966884367 * 2249966884367 := rfl
  have hBridge36 : (q11EdgeS002G036082F00LogY * q11EdgeS002G036082F00LogY) = N3.frac (2595253316840498304225) (5062350980748145148990689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G036082F00LogY ^ 2) = (q11EdgeS002G036082F00LogY * q11EdgeS002G036082F00LogY) := pow_two q11EdgeS002G036082F00LogY
  have hBridge38 : (q11EdgeS002G036082F00LogY ^ 2) = N3.frac (2595253316840498304225) (5062350980748145148990689) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5062350980748145148990689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5062350980748145148990689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5062350980748145148990689 - (2595253316840498304225 : Int) * 1) * (5062350980748145148990689 : Int) = (5059755727431304650686464 : Int) * 1 * 5062350980748145148990689 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G036082F00LogY ^ 2)) = N3.frac (5059755727431304650686464) (5062350980748145148990689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (37869505941354227882484652658038998268258994644228434894164629799436598379217521044594617630966937527695932702568587426735791337479947571179608095491877099745487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5062350980748145148990689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (37850091846741829838866216530362631757269193549501223930682417450222292582506793592080797228767811454937074171701563481299547090445471894461153536371470538637312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5059755727431304650686464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (15565691038783362369027365316511093030212848541124158187760318148632026919366961083209324836030975360191747110450867678829753518070068359375 : Int) * 5062350980748145148990689 * (37850091846741829838866216530362631757269193549501223930682417450222292582506793592080797228767811454937074171701563481299547090445471894461153536371470538637312 : Int) = (15565691038783362369027365316511093030212848541124158187760318148632026919366961083209324836030975360191747110450867678829753518070068359375 : Int) * 37869505941354227882484652658038998268258994644228434894164629799436598379217521044594617630966937527695932702568587426735791337479947571179608095491877099745487 * (5059755727431304650686464 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G036082F00LogY * q11EdgeS002G036082F00LogP6) / ((1 : Rat) - (q11EdgeS002G036082F00LogY ^ 2))) = N3.frac (15565691038783362369027365316511093030212848541124158187760318148632026919366961083209324836030975360191747110450867678829753518070068359375) (37850091846741829838866216530362631757269193549501223930682417450222292582506793592080797228767811454937074171701563481299547090445471894461153536371470538637312) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (37850091846741829838866216530362631757269193549501223930682417450222292582506793592080797228767811454937074171701563481299547090445471894461153536371470538637312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (18925045923370914919433108265181315878634596774750611965341208725111146291253396796040398614383905727468537085850781740649773545222735947230576768185735269318656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (15565691038783362369027365316511093030212848541124158187760318148632026919366961083209324836030975360191747110450867678829753518070068359375 : Int) * (18925045923370914919433108265181315878634596774750611965341208725111146291253396796040398614383905727468537085850781740649773545222735947230576768185735269318656 : Int) = (15565691038783362369027365316511093030212848541124158187760318148632026919366961083209324836030975360191747110450867678829753518070068359375 : Int) * 1 * 37850091846741829838866216530362631757269193549501223930682417450222292582506793592080797228767811454937074171701563481299547090445471894461153536371470538637312 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G036082F00LogY * q11EdgeS002G036082F00LogP6) / ((1 : Rat) - (q11EdgeS002G036082F00LogY ^ 2)))) = N3.frac (15565691038783362369027365316511093030212848541124158187760318148632026919366961083209324836030975360191747110450867678829753518070068359375) (18925045923370914919433108265181315878634596774750611965341208725111146291253396796040398614383905727468537085850781740649773545222735947230576768185735269318656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS002G036082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G036082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G036082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G036082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((71903453537 : Int) * 1099511627776 - (1150455256591 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G036082F00LogUp - q11EdgeS002G036082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1150455256591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1150455256591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1150455256591 : Int) = (1 : Int) * 1099511627776 * (1150455256591 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G036082F00LogUp - q11EdgeS002G036082F00LogDown) / q11EdgeS002G036082F00LogDown) = N3.frac (1) (1150455256591) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (576007465419424228842258972134350350683636808952492012055285263252206100259502339773085534248869230459372286352936760549043284437707408291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (18925045923370914919433108265181315878634596774750611965341208725111146291253396796040398614383905727468537085850781740649773545222735947230576768185735269318656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1457228536099560448796349336418961322654863951655797121331273071833558264426511553295110693307560741015077355610510194030032562982150667936754411150301615737536512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((26088318650967635832531726025804942131630797273862533823668905256039908117513181235051626369168310401829634942844908040927637228485415240 : Int) * 18925045923370914919433108265181315878634596774750611965341208725111146291253396796040398614383905727468537085850781740649773545222735947230576768185735269318656 - (15565691038783362369027365316511093030212848541124158187760318148632026919366961083209324836030975360191747110450867678829753518070068359375 : Int) * 576007465419424228842258972134350350683636808952492012055285263252206100259502339773085534248869230459372286352936760549043284437707408291) * (1457228536099560448796349336418961322654863951655797121331273071833558264426511553295110693307560741015077355610510194030032562982150667936754411150301615737536512 : Int) = (66000259856643211327829228578392134901095525203095336670629605382235327696648261545745214252716070331090159604233658008867752696338810438794759525412543779983805 : Int) * 576007465419424228842258972134350350683636808952492012055285263252206100259502339773085534248869230459372286352936760549043284437707408291 * 18925045923370914919433108265181315878634596774750611965341208725111146291253396796040398614383905727468537085850781740649773545222735947230576768185735269318656 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G036082F00LogY * q11EdgeS002G036082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G036082F00LogY * q11EdgeS002G036082F00LogP6) / ((1 : Rat) - (q11EdgeS002G036082F00LogY ^ 2))))) = N3.frac (66000259856643211327829228578392134901095525203095336670629605382235327696648261545745214252716070331090159604233658008867752696338810438794759525412543779983805) (1457228536099560448796349336418961322654863951655797121331273071833558264426511553295110693307560741015077355610510194030032562982150667936754411150301615737536512) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G036082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1457228536099560448796349336418961322654863951655797121331273071833558264426511553295110693307560741015077355610510194030032562982150667936754411150301615737536512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (694860714006214355848478954514961873366767860248468933740269218365458614552741791389041277555256243236101796918158623709694177142215093582513051581526573056000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((66000259856643211327829228578392134901095525203095336670629605382235327696648261545745214252716070331090159604233658008867752696338810438794759525412543779983805 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 1457228536099560448796349336418961322654863951655797121331273071833558264426511553295110693307560741015077355610510194030032562982150667936754411150301615737536512) * (694860714006214355848478954514961873366767860248468933740269218365458614552741791389041277555256243236101796918158623709694177142215093582513051581526573056000000000000000000000 : Int) = (1476393610736543481306386961239012144129932633878665807013098181625935135962737184740411670741045952083171010014394995554413455159295586058667022165044029373464958510684126195681 : Int) * 1457228536099560448796349336418961322654863951655797121331273071833558264426511553295110693307560741015077355610510194030032562982150667936754411150301615737536512 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G036082F00LogY * q11EdgeS002G036082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G036082F00LogY * q11EdgeS002G036082F00LogP6) / ((1 : Rat) - (q11EdgeS002G036082F00LogY ^ 2))))) + ((q11EdgeS002G036082F00LogK : Rat) * L2.lo)) = N3.frac (1476393610736543481306386961239012144129932633878665807013098181625935135962737184740411670741045952083171010014394995554413455159295586058667022165044029373464958510684126195681) (694860714006214355848478954514961873366767860248468933740269218365458614552741791389041277555256243236101796918158623709694177142215093582513051581526573056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (576007465419424228842258972134350350683636808952492012055285263252206100259502339773085534248869230459372286352936760549043284437707408291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (18925045923370914919433108265181315878634596774750611965341208725111146291253396796040398614383905727468537085850781740649773545222735947230576768185735269318656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1457228536099560448796349336418961322654863951655797121331273071833558264426511553295110693307560741015077355610510194030032562982150667936754411150301615737536512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((26088318650967635832531726025804942131630797273862533823668905256039908117513181235051626369168310401829634942844908040927637228485415240 : Int) * 18925045923370914919433108265181315878634596774750611965341208725111146291253396796040398614383905727468537085850781740649773545222735947230576768185735269318656 + (15565691038783362369027365316511093030212848541124158187760318148632026919366961083209324836030975360191747110450867678829753518070068359375 : Int) * 576007465419424228842258972134350350683636808952492012055285263252206100259502339773085534248869230459372286352936760549043284437707408291) * (1457228536099560448796349336418961322654863951655797121331273071833558264426511553295110693307560741015077355610510194030032562982150667936754411150301615737536512 : Int) = (66000259856643211330226344998364772705925739461838044997282384057568448057563350540634546398298582337904395628982428214337281751348244061334541567195334307327555 : Int) * 576007465419424228842258972134350350683636808952492012055285263252206100259502339773085534248869230459372286352936760549043284437707408291 * 18925045923370914919433108265181315878634596774750611965341208725111146291253396796040398614383905727468537085850781740649773545222735947230576768185735269318656 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G036082F00LogY * q11EdgeS002G036082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G036082F00LogY * q11EdgeS002G036082F00LogP6) / ((1 : Rat) - (q11EdgeS002G036082F00LogY ^ 2))))) = N3.frac (66000259856643211330226344998364772705925739461838044997282384057568448057563350540634546398298582337904395628982428214337281751348244061334541567195334307327555) (1457228536099560448796349336418961322654863951655797121331273071833558264426511553295110693307560741015077355610510194030032562982150667936754411150301615737536512) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1457228536099560448796349336418961322654863951655797121331273071833558264426511553295110693307560741015077355610510194030032562982150667936754411150301615737536512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1150455256591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1457228536099560448796349336418961322654863951655797121331273071833558264426511553295110693307560741015077355610510194030032562982150667936754411150301615737536512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((66000259856643211330226344998364772705925739461838044997282384057568448057563350540634546398298582337904395628982428214337281751348244061334541567195334307327555 : Int) * 1150455256591 + (1 : Int) * 1457228536099560448796349336418961322654863951655797121331273071833558264426511553295110693307560741015077355610510194030032562982150667936754411150301615737536512) * (1457228536099560448796349336418961322654863951655797121331273071833558264426511553295110693307560741015077355610510194030032562982150667936754411150301615737536512 : Int) = (66000259857909865142055223327210864086702499819926928881720273700821536287768266150473271345529754142376501239121918019943482327406777903637711649922637603909187 : Int) * 1457228536099560448796349336418961322654863951655797121331273071833558264426511553295110693307560741015077355610510194030032562982150667936754411150301615737536512 * 1150455256591 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G036082F00LogY * q11EdgeS002G036082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G036082F00LogY * q11EdgeS002G036082F00LogP6) / ((1 : Rat) - (q11EdgeS002G036082F00LogY ^ 2))))) + ((q11EdgeS002G036082F00LogUp - q11EdgeS002G036082F00LogDown) / q11EdgeS002G036082F00LogDown)) = N3.frac (66000259857909865142055223327210864086702499819926928881720273700821536287768266150473271345529754142376501239121918019943482327406777903637711649922637603909187) (1457228536099560448796349336418961322654863951655797121331273071833558264426511553295110693307560741015077355610510194030032562982150667936754411150301615737536512) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G036082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1457228536099560448796349336418961322654863951655797121331273071833558264426511553295110693307560741015077355610510194030032562982150667936754411150301615737536512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (694860714006214355848478954514961873366767860248468933740269218365458614552741791389041277555256243236101796918158623709694177142215093582513051581526573056000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((66000259857909865142055223327210864086702499819926928881720273700821536287768266150473271345529754142376501239121918019943482327406777903637711649922637603909187 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 1457228536099560448796349336418961322654863951655797121331273071833558264426511553295110693307560741015077355610510194030032562982150667936754411150301615737536512) * (694860714006214355848478954514961873366767860248468933740269218365458614552741791389041277555256243236101796918158623709694177142215093582513051581526573056000000000000000000000 : Int) = (1476393610737147468913674215742795089062868359389305224746793812735913621048755663048244737627038583266400300840625493979954837804854657621878963795148354585817542030357905133599 : Int) * 1457228536099560448796349336418961322654863951655797121331273071833558264426511553295110693307560741015077355610510194030032562982150667936754411150301615737536512 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G036082F00LogY * q11EdgeS002G036082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G036082F00LogY * q11EdgeS002G036082F00LogP6) / ((1 : Rat) - (q11EdgeS002G036082F00LogY ^ 2))))) + ((q11EdgeS002G036082F00LogUp - q11EdgeS002G036082F00LogDown) / q11EdgeS002G036082F00LogDown)) + ((q11EdgeS002G036082F00LogK : Rat) * L2.hi)) = N3.frac (1476393610737147468913674215742795089062868359389305224746793812735913621048755663048244737627038583266400300840625493979954837804854657621878963795148354585817542030357905133599) (694860714006214355848478954514961873366767860248468933740269218365458614552741791389041277555256243236101796918158623709694177142215093582513051581526573056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (694860714006214355848478954514961873366767860248468933740269218365458614552741791389041277555256243236101796918158623709694177142215093582513051581526573056000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2336168831332 : Int) * 694860714006214355848478954514961873366767860248468933740269218365458614552741791389041277555256243236101796918158623709694177142215093582513051581526573056000000000000000000000 ≤ (1476393610736543481306386961239012144129932633878665807013098181625935135962737184740411670741045952083171010014394995554413455159295586058667022165044029373464958510684126195681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 606157930965096298232795774754705238350917869771374736551072844690400208720961766663967137102390699021607552587629409659452468466340948606263966389974162786608280777418610835456 rfl
  have hInt114 : (1476393610736543481306386961239012144129932633878665807013098181625935135962737184740411670741045952083171010014394995554413455159295586058667022165044029373464958510684126195681 : Int) * 1099511627776 < ((2336168831332 : Int)+1) * 694860714006214355848478954514961873366767860248468933740269218365458614552741791389041277555256243236101796918158623709694177142215093582513051581526573056000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88702783041118057615683179760256635015849990477094197189196373675058405831780024725074140452865544214494244330529214050241708675874144976249085191552410269391719222581389164543 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G036082F00LogY * q11EdgeS002G036082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G036082F00LogY * q11EdgeS002G036082F00LogP6) / ((1 : Rat) - (q11EdgeS002G036082F00LogY ^ 2))))) + ((q11EdgeS002G036082F00LogK : Rat) * L2.lo))) = N3.frac (2336168831332) 1099511627776 := root129_rdn_cert (2336168831332 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (694860714006214355848478954514961873366767860248468933740269218365458614552741791389041277555256243236101796918158623709694177142215093582513051581526573056000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2336168831334 : Int)-1) * 694860714006214355848478954514961873366767860248468933740269218365458614552741791389041277555256243236101796918158623709694177142215093582513051581526573056000000000000000000000 < (1476393610737147468913674215742795089062868359389305224746793812735913621048755663048244737627038583266400300840625493979954837804854657621878963795148354585817542030357905133599 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 575388614203822581456689753238874075570825008487430048682873439591658057228301358370967185360788924376305037712281552618090323354560675621256413740313557886116281312823239245823 rfl
  have hInt118 : (1476393610737147468913674215742795089062868359389305224746793812735913621048755663048244737627038583266400300840625493979954837804854657621878963795148354585817542030357905133599 : Int) * 1099511627776 ≤ (2336168831334 : Int) * 694860714006214355848478954514961873366767860248468933740269218365458614552741791389041277555256243236101796918158623709694177142215093582513051581526573056000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 119472099802391774391789201276087797795942851761038885057395778773800557324440433018074092194467318859796759205877071091603853787654417961256637841213015169883718687176760754176 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G036082F00LogY * q11EdgeS002G036082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G036082F00LogY * q11EdgeS002G036082F00LogP6) / ((1 : Rat) - (q11EdgeS002G036082F00LogY ^ 2))))) + ((q11EdgeS002G036082F00LogUp - q11EdgeS002G036082F00LogDown) / q11EdgeS002G036082F00LogDown)) + ((q11EdgeS002G036082F00LogK : Rat) * L2.hi))) = N3.frac (2336168831334) 1099511627776 := root129_rup_cert (2336168831334 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G036082F00LogPositive.lo = N3.frac (584042207833) (274877906944) := rfl
  have hBridge121 : q11EdgeS002G036082F00LogPositive.hi = N3.frac (1168084415667) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2336168831332 : Int) * 274877906944 = (584042207833 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G036082F00LogY * q11EdgeS002G036082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G036082F00LogY * q11EdgeS002G036082F00LogP6) / ((1 : Rat) - (q11EdgeS002G036082F00LogY ^ 2))))) + ((q11EdgeS002G036082F00LogK : Rat) * L2.lo))) = q11EdgeS002G036082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2336168831334 : Int) * 549755813888 = (1168084415667 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G036082F00LogY * q11EdgeS002G036082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G036082F00LogY * q11EdgeS002G036082F00LogP6) / ((1 : Rat) - (q11EdgeS002G036082F00LogY ^ 2))))) + ((q11EdgeS002G036082F00LogUp - q11EdgeS002G036082F00LogDown) / q11EdgeS002G036082F00LogDown)) + ((q11EdgeS002G036082F00LogK : Rat) * L2.hi))) = q11EdgeS002G036082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G036082F00LogValue : QI := ⟨((584042207833 : Rat) / 274877906944), ((1168084415667 : Rat) / 549755813888)⟩
theorem q11EdgeS002G036082F00LogValue_exact : logI q11EdgeS002G036082F00LogArgument = q11EdgeS002G036082F00LogValue := by
  refine q11LogI082_exact q11EdgeS002G036082F00LogArgument q11EdgeS002G036082F00LogK q11EdgeS002G036082F00LogPositive q11EdgeS002G036082F00LogValue q11EdgeS002G036082F00LogK_exact q11EdgeS002G036082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082F00LogArgument = N3.frac (212639598076286035738323641537088803666595801) (25402955620278014310395841134808420025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25402955620278014310395841134808420025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25402955620278014310395841134808420024999999 rfl
  have hInt7 : (0 : Int) * 25402955620278014310395841134808420025000000 < (212639598076286035738323641537088803666595801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 212639598076286035738323641537088803666595800 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G036082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G036082F00LogPositive.lo = N3.frac (584042207833) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G036082F00LogPositive.hi = N3.frac (1168084415667) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G036082F00LogValue.lo = N3.frac (584042207833) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G036082F00LogValue.hi = N3.frac (1168084415667) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (584042207833 : Int) * 274877906944 = (584042207833 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G036082F00LogPositive.lo = q11EdgeS002G036082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1168084415667 : Int) * 549755813888 = (1168084415667 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G036082F00LogPositive.hi = q11EdgeS002G036082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G036082F00AtanMagnitude : Rat := ((692668525839223133969 : Rat) / 48849489950000000000)
def q11EdgeS002G036082F00AtanReduced : Rat := ((48849489950000000000 : Rat) / 692668525839223133969)
def q11EdgeS002G036082F00AtanRatio : Rat := ((48849489950000000000 : Rat) / 692668525839223133969)
def q11EdgeS002G036082F00AtanDown : Rat := ((77541537123 : Rat) / 1099511627776)
def q11EdgeS002G036082F00AtanUp : Rat := ((19385384281 : Rat) / 274877906944)
def q11EdgeS002G036082F00AtanIndex : Nat := 0
theorem q11EdgeS002G036082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G036082F00AtanArgument = q11EdgeS002G036082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G036082F00AtanArgument = N3.frac (692668525839223133969) (48849489950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (48849489950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48849489949999999999 rfl
  have hInt5 : (0 : Int) * 48849489950000000000 ≤ (692668525839223133969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 692668525839223133969 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G036082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G036082F00AtanMagnitude = N3.frac (692668525839223133969) (48849489950000000000) := rfl
  have hInt8 : (48849489950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48849489950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (692668525839223133969 : Int) * 48849489950000000000 = (692668525839223133969 : Int) * 48849489950000000000 := rfl
  have hBridge11 : q11EdgeS002G036082F00AtanArgument = q11EdgeS002G036082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G036082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G036082F00AtanMagnitude = q11EdgeS002G036082F00AtanReduced := by
  have hBridge1 : q11EdgeS002G036082F00AtanMagnitude = N3.frac (692668525839223133969) (48849489950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (48849489950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48849489949999999999 rfl
  have hInt5 : (1 : Int) * 48849489950000000000 < (692668525839223133969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 643819035889223133968 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G036082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (48849489950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (692668525839223133969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (692668525839223133969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 48849489950000000000 * (692668525839223133969 : Int) = (48849489950000000000 : Int) * 1 * (692668525839223133969 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G036082F00AtanMagnitude) = N3.frac (48849489950000000000) (692668525839223133969) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G036082F00AtanReduced = N3.frac (48849489950000000000) (692668525839223133969) := rfl
  have hInt14 : (692668525839223133969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (692668525839223133969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (48849489950000000000 : Int) * 692668525839223133969 = (48849489950000000000 : Int) * 692668525839223133969 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G036082F00AtanMagnitude) = q11EdgeS002G036082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G036082F00AtanIndex_exact : atIdx q11EdgeS002G036082F00AtanReduced = q11EdgeS002G036082F00AtanIndex := by
  have hBridge1 : q11EdgeS002G036082F00AtanReduced = N3.frac (48849489950000000000) (692668525839223133969) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (692668525839223133969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 692668525839223133968 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (48849489950000000000 : Int) * 8 < (1 : Int) * 692668525839223133969 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 301872606239223133968 rfl
  have hBridge13 : q11EdgeS002G036082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G036082F00AtanIndex]
theorem q11EdgeS002G036082F00AtanRatio_exact : (q11EdgeS002G036082F00AtanReduced - (q11EdgeS002G036082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G036082F00AtanReduced * ((q11EdgeS002G036082F00AtanIndex : Rat) / 4)) = q11EdgeS002G036082F00AtanRatio := by
  have hBridge1 : q11EdgeS002G036082F00AtanReduced = N3.frac (48849489950000000000) (692668525839223133969) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G036082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G036082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G036082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G036082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (692668525839223133969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (692668525839223133969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((48849489950000000000 : Int) * 1 - (0 : Int) * 692668525839223133969) * (692668525839223133969 : Int) = (48849489950000000000 : Int) * 692668525839223133969 * 1 := rfl
  have hBridge16 : (q11EdgeS002G036082F00AtanReduced - ((q11EdgeS002G036082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (48849489950000000000) (692668525839223133969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (692668525839223133969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48849489950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 692668525839223133969 * 1 := rfl
  have hBridge22 : (q11EdgeS002G036082F00AtanReduced * ((q11EdgeS002G036082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G036082F00AtanReduced * ((q11EdgeS002G036082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (692668525839223133969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (692668525839223133969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (48849489950000000000 : Int) * 1 * (692668525839223133969 : Int) = (48849489950000000000 : Int) * 692668525839223133969 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G036082F00AtanReduced - ((q11EdgeS002G036082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G036082F00AtanReduced * ((q11EdgeS002G036082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (48849489950000000000) (692668525839223133969) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G036082F00AtanRatio = N3.frac (48849489950000000000) (692668525839223133969) := rfl
  have hInt35 : (692668525839223133969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (692668525839223133969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (48849489950000000000 : Int) * 692668525839223133969 = (48849489950000000000 : Int) * 692668525839223133969 := rfl
  have hBridge38 : ((q11EdgeS002G036082F00AtanReduced - ((q11EdgeS002G036082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G036082F00AtanReduced * ((q11EdgeS002G036082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G036082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G036082F00AtanDown_exact : rdn q11EdgeS002G036082F00AtanRatio = q11EdgeS002G036082F00AtanDown := by
  have hBridge1 : q11EdgeS002G036082F00AtanRatio = N3.frac (48849489950000000000) (692668525839223133969) := rfl
  have hInt2 : 0 < (692668525839223133969 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (77541537123 : Int) * 692668525839223133969 ≤ (48849489950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 656047479062384168813 rfl
  have hInt4 : (48849489950000000000 : Int) * 1099511627776 < ((77541537123 : Int)+1) * 692668525839223133969 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36621046776838965155 rfl
  have hBridge5 : (rdn q11EdgeS002G036082F00AtanRatio) = N3.frac (77541537123) 1099511627776 := root129_rdn_cert (77541537123 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G036082F00AtanDown = N3.frac (77541537123) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (77541537123 : Int) * 1099511627776 = (77541537123 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G036082F00AtanRatio) = q11EdgeS002G036082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G036082F00AtanUp_exact : rup q11EdgeS002G036082F00AtanRatio = q11EdgeS002G036082F00AtanUp := by
  have hBridge1 : q11EdgeS002G036082F00AtanRatio = N3.frac (48849489950000000000) (692668525839223133969) := rfl
  have hInt2 : 0 < (692668525839223133969 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((77541537124 : Int)-1) * 692668525839223133969 < (48849489950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 656047479062384168812 rfl
  have hInt4 : (48849489950000000000 : Int) * 1099511627776 ≤ (77541537124 : Int) * 692668525839223133969 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36621046776838965156 rfl
  have hBridge5 : (rup q11EdgeS002G036082F00AtanRatio) = N3.frac (77541537124) 1099511627776 := root129_rup_cert (77541537124 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G036082F00AtanUp = N3.frac (19385384281) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (77541537124 : Int) * 274877906944 = (19385384281 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G036082F00AtanRatio) = q11EdgeS002G036082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G036082F00AtanH0 : Rat := ((992522915523248725839944673366758385210833374894641695880311100830768643035441689872066922215403357465202830278293236135717 : Rat) / (385 * 2 ^ 400))
def q11EdgeS002G036082F00AtanH1 : Rat := ((819909663981572467025076111654759706034303952356606155376277501080114130267643959016135840835925001 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS002G036082F00AtanH2 : Rat := ((135565770415397025383246050121443078170592546434687216166187706180497947157 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G036082F00AtanH3 : Rat := ((16014581632788755428722890450689529417402378832311 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G036082F00AtanH4 : Rat := ((13244069805946342637713775 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G036082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G036082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G036082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G036082F00AtanP1 : Rat := ((6012689979397587117129 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G036082F00AtanP2 : Rat := ((36152440788348156591040150616288949165202641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G036082F00AtanP3 : Rat := ((217373418458865565808286130430204352529074611012088288198287137689 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G036082F00AtanP4 : Rat := ((1306998974955019482029183165983860584671850048844089093059548297222025015120530593374881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G036082F00AtanP5 : Rat := ((7858579639794963569889564475974665971199734018877048290621243718274961356321983540953365172098265683553436649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G036082F00AtanP6 : Rat := ((47251203052493077095059785271773230591809080368695464280134346685161576972162881272697172051337488245787076051478361836896444260721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G036082F00AtanH6_exact : hsum (-q11EdgeS002G036082F00AtanDown ^ 2) 6 0 = q11EdgeS002G036082F00AtanH6 := by
  have hBridge1 : q11EdgeS002G036082F00AtanDown = N3.frac (77541537123) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77541537123 : Int) * (77541537123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6012689979397587117129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G036082F00AtanDown * q11EdgeS002G036082F00AtanDown) = N3.frac (6012689979397587117129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F00AtanDown ^ 2) = (q11EdgeS002G036082F00AtanDown * q11EdgeS002G036082F00AtanDown) := pow_two q11EdgeS002G036082F00AtanDown
  have hBridge8 : (q11EdgeS002G036082F00AtanDown ^ 2) = N3.frac (6012689979397587117129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082F00AtanDown ^ 2)) = N3.frac (-6012689979397587117129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6012689979397587117129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G036082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G036082F00AtanH5_exact : hsum (-q11EdgeS002G036082F00AtanDown ^ 2) 5 1 = q11EdgeS002G036082F00AtanH5 := by
  have hBridge1 : q11EdgeS002G036082F00AtanDown = N3.frac (77541537123) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77541537123 : Int) * (77541537123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6012689979397587117129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G036082F00AtanDown * q11EdgeS002G036082F00AtanDown) = N3.frac (6012689979397587117129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F00AtanDown ^ 2) = (q11EdgeS002G036082F00AtanDown * q11EdgeS002G036082F00AtanDown) := pow_two q11EdgeS002G036082F00AtanDown
  have hBridge8 : (q11EdgeS002G036082F00AtanDown ^ 2) = N3.frac (6012689979397587117129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082F00AtanDown ^ 2)) = N3.frac (-6012689979397587117129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6012689979397587117129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6012689979397587117129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G036082F00AtanDown ^ 2)) * q11EdgeS002G036082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G036082F00AtanDown ^ 2)) * q11EdgeS002G036082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G036082F00AtanDown ^ 2)) * q11EdgeS002G036082F00AtanH6)) = q11EdgeS002G036082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082F00AtanDown ^ 2) 5 0 q11EdgeS002G036082F00AtanH6 q11EdgeS002G036082F00AtanH5 q11EdgeS002G036082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8ce5c527aace0b00 : q11EdgeS002G036082F00AtanH4 = N3.frac (13244069805946342637713775) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G036082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F00AtanH4_exact : hsum (-q11EdgeS002G036082F00AtanDown ^ 2) 4 2 = q11EdgeS002G036082F00AtanH4 := by
  have hBridge1 : q11EdgeS002G036082F00AtanDown = N3.frac (77541537123) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77541537123 : Int) * (77541537123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6012689979397587117129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G036082F00AtanDown * q11EdgeS002G036082F00AtanDown) = N3.frac (6012689979397587117129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F00AtanDown ^ 2) = (q11EdgeS002G036082F00AtanDown * q11EdgeS002G036082F00AtanDown) := pow_two q11EdgeS002G036082F00AtanDown
  have hBridge8 : (q11EdgeS002G036082F00AtanDown ^ 2) = N3.frac (6012689979397587117129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082F00AtanDown ^ 2)) = N3.frac (-6012689979397587117129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6012689979397587117129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082F00AtanH4 = N3.frac (13244069805946342637713775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8ce5c527aace0b00
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6012689979397587117129 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6012689979397587117129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G036082F00AtanDown ^ 2)) * q11EdgeS002G036082F00AtanH5) = N3.frac (-6012689979397587117129) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6012689979397587117129 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13244069805946342637713775 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G036082F00AtanDown ^ 2)) * q11EdgeS002G036082F00AtanH5)) = N3.frac (13244069805946342637713775) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13244069805946342637713775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13244069805946342637713775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G036082F00AtanDown ^ 2)) * q11EdgeS002G036082F00AtanH5)) = q11EdgeS002G036082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082F00AtanDown ^ 2) 4 1 q11EdgeS002G036082F00AtanH5 q11EdgeS002G036082F00AtanH4 q11EdgeS002G036082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5aee1076ea1e5619 : q11EdgeS002G036082F00AtanH3 = N3.frac (16014581632788755428722890450689529417402378832311) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G036082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F00AtanH3_exact : hsum (-q11EdgeS002G036082F00AtanDown ^ 2) 3 3 = q11EdgeS002G036082F00AtanH3 := by
  have hBridge1 : q11EdgeS002G036082F00AtanDown = N3.frac (77541537123) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77541537123 : Int) * (77541537123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6012689979397587117129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G036082F00AtanDown * q11EdgeS002G036082F00AtanDown) = N3.frac (6012689979397587117129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F00AtanDown ^ 2) = (q11EdgeS002G036082F00AtanDown * q11EdgeS002G036082F00AtanDown) := pow_two q11EdgeS002G036082F00AtanDown
  have hBridge8 : (q11EdgeS002G036082F00AtanDown ^ 2) = N3.frac (6012689979397587117129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082F00AtanDown ^ 2)) = N3.frac (-6012689979397587117129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6012689979397587117129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082F00AtanH3 = N3.frac (16014581632788755428722890450689529417402378832311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5aee1076ea1e5619
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082F00AtanH4 = N3.frac (13244069805946342637713775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8ce5c527aace0b00
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6012689979397587117129 : Int) * (13244069805946342637713775 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-8848053978739524502520387027083399830411305775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082F00AtanDown ^ 2)) * q11EdgeS002G036082F00AtanH4) = N3.frac (-8848053978739524502520387027083399830411305775) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-8848053978739524502520387027083399830411305775 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16014581632788755428722890450689529417402378832311 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G036082F00AtanDown ^ 2)) * q11EdgeS002G036082F00AtanH4)) = N3.frac (16014581632788755428722890450689529417402378832311) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16014581632788755428722890450689529417402378832311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16014581632788755428722890450689529417402378832311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G036082F00AtanDown ^ 2)) * q11EdgeS002G036082F00AtanH4)) = q11EdgeS002G036082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082F00AtanDown ^ 2) 3 2 q11EdgeS002G036082F00AtanH4 q11EdgeS002G036082F00AtanH3 q11EdgeS002G036082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5d7da119a8b45274 : q11EdgeS002G036082F00AtanH2 = N3.frac (135565770415397025383246050121443078170592546434687216166187706180497947157) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G036082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F00AtanH2_exact : hsum (-q11EdgeS002G036082F00AtanDown ^ 2) 2 4 = q11EdgeS002G036082F00AtanH2 := by
  have hBridge1 : q11EdgeS002G036082F00AtanDown = N3.frac (77541537123) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77541537123 : Int) * (77541537123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6012689979397587117129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G036082F00AtanDown * q11EdgeS002G036082F00AtanDown) = N3.frac (6012689979397587117129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F00AtanDown ^ 2) = (q11EdgeS002G036082F00AtanDown * q11EdgeS002G036082F00AtanDown) := pow_two q11EdgeS002G036082F00AtanDown
  have hBridge8 : (q11EdgeS002G036082F00AtanDown ^ 2) = N3.frac (6012689979397587117129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082F00AtanDown ^ 2)) = N3.frac (-6012689979397587117129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6012689979397587117129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082F00AtanH2 = N3.frac (135565770415397025383246050121443078170592546434687216166187706180497947157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5d7da119a8b45274
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082F00AtanH3 = N3.frac (16014581632788755428722890450689529417402378832311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5aee1076ea1e5619
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-6012689979397587117129 : Int) * (16014581632788755428722890450689529417402378832311 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-96290714507713598933571487152329509624742724947088721835194263806755119 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082F00AtanDown ^ 2)) * q11EdgeS002G036082F00AtanH3) = N3.frac (-96290714507713598933571487152329509624742724947088721835194263806755119) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-96290714507713598933571487152329509624742724947088721835194263806755119 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135565770415397025383246050121443078170592546434687216166187706180497947157 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G036082F00AtanDown ^ 2)) * q11EdgeS002G036082F00AtanH3)) = N3.frac (135565770415397025383246050121443078170592546434687216166187706180497947157) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135565770415397025383246050121443078170592546434687216166187706180497947157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135565770415397025383246050121443078170592546434687216166187706180497947157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G036082F00AtanDown ^ 2)) * q11EdgeS002G036082F00AtanH3)) = q11EdgeS002G036082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082F00AtanDown ^ 2) 2 3 q11EdgeS002G036082F00AtanH3 q11EdgeS002G036082F00AtanH2 q11EdgeS002G036082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1e9c4c4e7da56050 : q11EdgeS002G036082F00AtanH1 = N3.frac (819909663981572467025076111654759706034303952356606155376277501080114130267643959016135840835925001) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G036082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F00AtanH1_exact : hsum (-q11EdgeS002G036082F00AtanDown ^ 2) 1 5 = q11EdgeS002G036082F00AtanH1 := by
  have hBridge1 : q11EdgeS002G036082F00AtanDown = N3.frac (77541537123) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77541537123 : Int) * (77541537123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6012689979397587117129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G036082F00AtanDown * q11EdgeS002G036082F00AtanDown) = N3.frac (6012689979397587117129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F00AtanDown ^ 2) = (q11EdgeS002G036082F00AtanDown * q11EdgeS002G036082F00AtanDown) := pow_two q11EdgeS002G036082F00AtanDown
  have hBridge8 : (q11EdgeS002G036082F00AtanDown ^ 2) = N3.frac (6012689979397587117129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082F00AtanDown ^ 2)) = N3.frac (-6012689979397587117129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6012689979397587117129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082F00AtanH1 = N3.frac (819909663981572467025076111654759706034303952356606155376277501080114130267643959016135840835925001) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1e9c4c4e7da56050
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082F00AtanH2 = N3.frac (135565770415397025383246050121443078170592546434687216166187706180497947157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5d7da119a8b45274
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-6012689979397587117129 : Int) * (135565770415397025383246050121443078170592546434687216166187706180497947157 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-815114949325971565669081740172619362579096250235053684444505977146821385967550914234854211552253 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082F00AtanDown ^ 2)) * q11EdgeS002G036082F00AtanH2) = N3.frac (-815114949325971565669081740172619362579096250235053684444505977146821385967550914234854211552253) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-815114949325971565669081740172619362579096250235053684444505977146821385967550914234854211552253 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (819909663981572467025076111654759706034303952356606155376277501080114130267643959016135840835925001 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G036082F00AtanDown ^ 2)) * q11EdgeS002G036082F00AtanH2)) = N3.frac (819909663981572467025076111654759706034303952356606155376277501080114130267643959016135840835925001) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (819909663981572467025076111654759706034303952356606155376277501080114130267643959016135840835925001 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (819909663981572467025076111654759706034303952356606155376277501080114130267643959016135840835925001 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G036082F00AtanDown ^ 2)) * q11EdgeS002G036082F00AtanH2)) = q11EdgeS002G036082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082F00AtanDown ^ 2) 1 4 q11EdgeS002G036082F00AtanH2 q11EdgeS002G036082F00AtanH1 q11EdgeS002G036082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_35d5580b495155d8 : q11EdgeS002G036082F00AtanH0 = N3.frac (992522915523248725839944673366758385210833374894641695880311100830768643035441689872066922215403357465202830278293236135717) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G036082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F00AtanH0_exact : hsum (-q11EdgeS002G036082F00AtanDown ^ 2) 0 6 = q11EdgeS002G036082F00AtanH0 := by
  have hBridge1 : q11EdgeS002G036082F00AtanDown = N3.frac (77541537123) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77541537123 : Int) * (77541537123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6012689979397587117129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G036082F00AtanDown * q11EdgeS002G036082F00AtanDown) = N3.frac (6012689979397587117129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F00AtanDown ^ 2) = (q11EdgeS002G036082F00AtanDown * q11EdgeS002G036082F00AtanDown) := pow_two q11EdgeS002G036082F00AtanDown
  have hBridge8 : (q11EdgeS002G036082F00AtanDown ^ 2) = N3.frac (6012689979397587117129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082F00AtanDown ^ 2)) = N3.frac (-6012689979397587117129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6012689979397587117129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082F00AtanH0 = N3.frac (992522915523248725839944673366758385210833374894641695880311100830768643035441689872066922215403357465202830278293236135717) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_35d5580b495155d8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082F00AtanH1 = N3.frac (819909663981572467025076111654759706034303952356606155376277501080114130267643959016135840835925001) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1e9c4c4e7da56050
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-6012689979397587117129 : Int) * (819909663981572467025076111654759706034303952356606155376277501080114130267643959016135840835925001 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1643287540211081177584207854401186406103355344609356559492751437380691441042170060346538797449707637619890931214548814043 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082F00AtanDown ^ 2)) * q11EdgeS002G036082F00AtanH1) = N3.frac (-1643287540211081177584207854401186406103355344609356559492751437380691441042170060346538797449707637619890931214548814043) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1643287540211081177584207854401186406103355344609356559492751437380691441042170060346538797449707637619890931214548814043 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992522915523248725839944673366758385210833374894641695880311100830768643035441689872066922215403357465202830278293236135717 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G036082F00AtanDown ^ 2)) * q11EdgeS002G036082F00AtanH1)) = N3.frac (992522915523248725839944673366758385210833374894641695880311100830768643035441689872066922215403357465202830278293236135717) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992522915523248725839944673366758385210833374894641695880311100830768643035441689872066922215403357465202830278293236135717 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992522915523248725839944673366758385210833374894641695880311100830768643035441689872066922215403357465202830278293236135717 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G036082F00AtanDown ^ 2)) * q11EdgeS002G036082F00AtanH1)) = q11EdgeS002G036082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082F00AtanDown ^ 2) 0 5 q11EdgeS002G036082F00AtanH1 q11EdgeS002G036082F00AtanH0 q11EdgeS002G036082F00AtanH1_exact hBridge33
theorem q11EdgeS002G036082F00AtanP0_exact : (q11EdgeS002G036082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G036082F00AtanP0 := by
  have hBridge1 : q11EdgeS002G036082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G036082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a27994efa1315b10 : q11EdgeS002G036082F00AtanP1 = N3.frac (6012689979397587117129) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G036082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F00AtanP1_exact : (q11EdgeS002G036082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G036082F00AtanP1 := by
  have hBridge1 : q11EdgeS002G036082F00AtanP1 = N3.frac (6012689979397587117129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a27994efa1315b10
  have hBridge2 : q11EdgeS002G036082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G036082F00AtanDown = N3.frac (77541537123) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77541537123 : Int) * (77541537123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6012689979397587117129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G036082F00AtanDown * q11EdgeS002G036082F00AtanDown) = N3.frac (6012689979397587117129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082F00AtanDown ^ 2) = (q11EdgeS002G036082F00AtanDown * q11EdgeS002G036082F00AtanDown) := pow_two q11EdgeS002G036082F00AtanDown
  have hBridge10 : (q11EdgeS002G036082F00AtanDown ^ 2) = N3.frac (6012689979397587117129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6012689979397587117129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6012689979397587117129 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082F00AtanP0 * (q11EdgeS002G036082F00AtanDown ^ 2)) = N3.frac (6012689979397587117129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6012689979397587117129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6012689979397587117129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082F00AtanP0 * (q11EdgeS002G036082F00AtanDown ^ 2)) = q11EdgeS002G036082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082F00AtanDown ^ 2) 0 q11EdgeS002G036082F00AtanP0 q11EdgeS002G036082F00AtanP1 q11EdgeS002G036082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_124b2da5223fc79b : q11EdgeS002G036082F00AtanP2 = N3.frac (36152440788348156591040150616288949165202641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G036082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F00AtanP2_exact : (q11EdgeS002G036082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G036082F00AtanP2 := by
  have hBridge1 : q11EdgeS002G036082F00AtanP2 = N3.frac (36152440788348156591040150616288949165202641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_124b2da5223fc79b
  have hBridge2 : q11EdgeS002G036082F00AtanP1 = N3.frac (6012689979397587117129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a27994efa1315b10
  have hBridge3 : q11EdgeS002G036082F00AtanDown = N3.frac (77541537123) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77541537123 : Int) * (77541537123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6012689979397587117129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G036082F00AtanDown * q11EdgeS002G036082F00AtanDown) = N3.frac (6012689979397587117129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082F00AtanDown ^ 2) = (q11EdgeS002G036082F00AtanDown * q11EdgeS002G036082F00AtanDown) := pow_two q11EdgeS002G036082F00AtanDown
  have hBridge10 : (q11EdgeS002G036082F00AtanDown ^ 2) = N3.frac (6012689979397587117129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6012689979397587117129 : Int) * (6012689979397587117129 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (36152440788348156591040150616288949165202641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082F00AtanP1 * (q11EdgeS002G036082F00AtanDown ^ 2)) = N3.frac (36152440788348156591040150616288949165202641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36152440788348156591040150616288949165202641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (36152440788348156591040150616288949165202641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082F00AtanP1 * (q11EdgeS002G036082F00AtanDown ^ 2)) = q11EdgeS002G036082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082F00AtanDown ^ 2) 1 q11EdgeS002G036082F00AtanP1 q11EdgeS002G036082F00AtanP2 q11EdgeS002G036082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_04a555817779c493 : q11EdgeS002G036082F00AtanP3 = N3.frac (217373418458865565808286130430204352529074611012088288198287137689) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G036082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F00AtanP3_exact : (q11EdgeS002G036082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G036082F00AtanP3 := by
  have hBridge1 : q11EdgeS002G036082F00AtanP3 = N3.frac (217373418458865565808286130430204352529074611012088288198287137689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_04a555817779c493
  have hBridge2 : q11EdgeS002G036082F00AtanP2 = N3.frac (36152440788348156591040150616288949165202641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_124b2da5223fc79b
  have hBridge3 : q11EdgeS002G036082F00AtanDown = N3.frac (77541537123) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77541537123 : Int) * (77541537123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6012689979397587117129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G036082F00AtanDown * q11EdgeS002G036082F00AtanDown) = N3.frac (6012689979397587117129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082F00AtanDown ^ 2) = (q11EdgeS002G036082F00AtanDown * q11EdgeS002G036082F00AtanDown) := pow_two q11EdgeS002G036082F00AtanDown
  have hBridge10 : (q11EdgeS002G036082F00AtanDown ^ 2) = N3.frac (6012689979397587117129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36152440788348156591040150616288949165202641 : Int) * (6012689979397587117129 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (217373418458865565808286130430204352529074611012088288198287137689 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082F00AtanP2 * (q11EdgeS002G036082F00AtanDown ^ 2)) = N3.frac (217373418458865565808286130430204352529074611012088288198287137689) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (217373418458865565808286130430204352529074611012088288198287137689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (217373418458865565808286130430204352529074611012088288198287137689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082F00AtanP2 * (q11EdgeS002G036082F00AtanDown ^ 2)) = q11EdgeS002G036082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082F00AtanDown ^ 2) 2 q11EdgeS002G036082F00AtanP2 q11EdgeS002G036082F00AtanP3 q11EdgeS002G036082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_50f978bc3be58194 : q11EdgeS002G036082F00AtanP4 = N3.frac (1306998974955019482029183165983860584671850048844089093059548297222025015120530593374881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G036082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F00AtanP4_exact : (q11EdgeS002G036082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G036082F00AtanP4 := by
  have hBridge1 : q11EdgeS002G036082F00AtanP4 = N3.frac (1306998974955019482029183165983860584671850048844089093059548297222025015120530593374881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_50f978bc3be58194
  have hBridge2 : q11EdgeS002G036082F00AtanP3 = N3.frac (217373418458865565808286130430204352529074611012088288198287137689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_04a555817779c493
  have hBridge3 : q11EdgeS002G036082F00AtanDown = N3.frac (77541537123) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77541537123 : Int) * (77541537123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6012689979397587117129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G036082F00AtanDown * q11EdgeS002G036082F00AtanDown) = N3.frac (6012689979397587117129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082F00AtanDown ^ 2) = (q11EdgeS002G036082F00AtanDown * q11EdgeS002G036082F00AtanDown) := pow_two q11EdgeS002G036082F00AtanDown
  have hBridge10 : (q11EdgeS002G036082F00AtanDown ^ 2) = N3.frac (6012689979397587117129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (217373418458865565808286130430204352529074611012088288198287137689 : Int) * (6012689979397587117129 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1306998974955019482029183165983860584671850048844089093059548297222025015120530593374881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082F00AtanP3 * (q11EdgeS002G036082F00AtanDown ^ 2)) = N3.frac (1306998974955019482029183165983860584671850048844089093059548297222025015120530593374881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1306998974955019482029183165983860584671850048844089093059548297222025015120530593374881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1306998974955019482029183165983860584671850048844089093059548297222025015120530593374881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082F00AtanP3 * (q11EdgeS002G036082F00AtanDown ^ 2)) = q11EdgeS002G036082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082F00AtanDown ^ 2) 3 q11EdgeS002G036082F00AtanP3 q11EdgeS002G036082F00AtanP4 q11EdgeS002G036082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ce9dd8b40c4224f9 : q11EdgeS002G036082F00AtanP5 = N3.frac (7858579639794963569889564475974665971199734018877048290621243718274961356321983540953365172098265683553436649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G036082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F00AtanP5_exact : (q11EdgeS002G036082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G036082F00AtanP5 := by
  have hBridge1 : q11EdgeS002G036082F00AtanP5 = N3.frac (7858579639794963569889564475974665971199734018877048290621243718274961356321983540953365172098265683553436649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ce9dd8b40c4224f9
  have hBridge2 : q11EdgeS002G036082F00AtanP4 = N3.frac (1306998974955019482029183165983860584671850048844089093059548297222025015120530593374881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_50f978bc3be58194
  have hBridge3 : q11EdgeS002G036082F00AtanDown = N3.frac (77541537123) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77541537123 : Int) * (77541537123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6012689979397587117129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G036082F00AtanDown * q11EdgeS002G036082F00AtanDown) = N3.frac (6012689979397587117129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082F00AtanDown ^ 2) = (q11EdgeS002G036082F00AtanDown * q11EdgeS002G036082F00AtanDown) := pow_two q11EdgeS002G036082F00AtanDown
  have hBridge10 : (q11EdgeS002G036082F00AtanDown ^ 2) = N3.frac (6012689979397587117129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1306998974955019482029183165983860584671850048844089093059548297222025015120530593374881 : Int) * (6012689979397587117129 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (7858579639794963569889564475974665971199734018877048290621243718274961356321983540953365172098265683553436649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082F00AtanP4 * (q11EdgeS002G036082F00AtanDown ^ 2)) = N3.frac (7858579639794963569889564475974665971199734018877048290621243718274961356321983540953365172098265683553436649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7858579639794963569889564475974665971199734018877048290621243718274961356321983540953365172098265683553436649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (7858579639794963569889564475974665971199734018877048290621243718274961356321983540953365172098265683553436649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082F00AtanP4 * (q11EdgeS002G036082F00AtanDown ^ 2)) = q11EdgeS002G036082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082F00AtanDown ^ 2) 4 q11EdgeS002G036082F00AtanP4 q11EdgeS002G036082F00AtanP5 q11EdgeS002G036082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_071b6bddab8771cc : q11EdgeS002G036082F00AtanP6 = N3.frac (47251203052493077095059785271773230591809080368695464280134346685161576972162881272697172051337488245787076051478361836896444260721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G036082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F00AtanP6_exact : (q11EdgeS002G036082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G036082F00AtanP6 := by
  have hBridge1 : q11EdgeS002G036082F00AtanP6 = N3.frac (47251203052493077095059785271773230591809080368695464280134346685161576972162881272697172051337488245787076051478361836896444260721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_071b6bddab8771cc
  have hBridge2 : q11EdgeS002G036082F00AtanP5 = N3.frac (7858579639794963569889564475974665971199734018877048290621243718274961356321983540953365172098265683553436649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ce9dd8b40c4224f9
  have hBridge3 : q11EdgeS002G036082F00AtanDown = N3.frac (77541537123) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77541537123 : Int) * (77541537123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6012689979397587117129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G036082F00AtanDown * q11EdgeS002G036082F00AtanDown) = N3.frac (6012689979397587117129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082F00AtanDown ^ 2) = (q11EdgeS002G036082F00AtanDown * q11EdgeS002G036082F00AtanDown) := pow_two q11EdgeS002G036082F00AtanDown
  have hBridge10 : (q11EdgeS002G036082F00AtanDown ^ 2) = N3.frac (6012689979397587117129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7858579639794963569889564475974665971199734018877048290621243718274961356321983540953365172098265683553436649 : Int) * (6012689979397587117129 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (47251203052493077095059785271773230591809080368695464280134346685161576972162881272697172051337488245787076051478361836896444260721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082F00AtanP5 * (q11EdgeS002G036082F00AtanDown ^ 2)) = N3.frac (47251203052493077095059785271773230591809080368695464280134346685161576972162881272697172051337488245787076051478361836896444260721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47251203052493077095059785271773230591809080368695464280134346685161576972162881272697172051337488245787076051478361836896444260721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (47251203052493077095059785271773230591809080368695464280134346685161576972162881272697172051337488245787076051478361836896444260721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082F00AtanP5 * (q11EdgeS002G036082F00AtanDown ^ 2)) = q11EdgeS002G036082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082F00AtanDown ^ 2) 5 q11EdgeS002G036082F00AtanP5 q11EdgeS002G036082F00AtanP6 q11EdgeS002G036082F00AtanP5_exact hBridge19
def q11EdgeS002G036082F00AtanSeries : QI := ⟨((1209533646352264414077755104623196089612459944221100609005432317874204614236598900470430613224558109823966127537162253346983047616200362636287963880082196783053 : Rat) / (5005 * 2 ^ 520)), ((1209533646367891586798891658744459539398666199403077401459830654505455025833118370425702351099557015176523680898825278588769307250705203092282688784278608289843 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G036082F00AtanShifted : QI := ⟨((1209533646352264414077755104623196089612459944221100609005432317874204614236598900470430613224558109823966127537162253346983047616200362636287963880082196783053 : Rat) / (5005 * 2 ^ 520)), ((1209533646367891586798891658744459539398666199403077401459830654505455025833118370425702351099557015176523680898825278588769307250705203092282688784278608289843 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G036082F00AtanPositive : QI := ⟨((491627153831716995254608431054487746915063590215867660544711042020970592113422207020708496819088316298879460794418802379913502445311426774990184040078002001642442135133843673 : Rat) / (95462799072265625 * 2 ^ 520)), ((491627153832015059921490609071982858453853669121554663205185478701274042135768087414467858981816856275089884852673797256030058226309480224471847053136528346180078558797795111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G036082F00AtanValue : QI := ⟨((824847729909 : Rat) / 549755813888), ((412423864955 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_37fd91b4e3be92fa : q11EdgeS002G036082F00AtanSeries.lo = N3.frac (1209533646352264414077755104623196089612459944221100609005432317874204614236598900470430613224558109823966127537162253346983047616200362636287963880082196783053) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G036082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bcdffdb24b493bd6 : q11EdgeS002G036082F00AtanSeries.hi = N3.frac (1209533646367891586798891658744459539398666199403077401459830654505455025833118370425702351099557015176523680898825278588769307250705203092282688784278608289843) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G036082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F00AtanSeries_exact : atser q11EdgeS002G036082F00AtanRatio = q11EdgeS002G036082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G036082F00AtanRatio q11EdgeS002G036082F00AtanDown q11EdgeS002G036082F00AtanUp q11EdgeS002G036082F00AtanH0 q11EdgeS002G036082F00AtanP6 q11EdgeS002G036082F00AtanSeries
    q11EdgeS002G036082F00AtanDown_exact q11EdgeS002G036082F00AtanUp_exact q11EdgeS002G036082F00AtanH0_exact q11EdgeS002G036082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082F00AtanDown = N3.frac (77541537123) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G036082F00AtanUp = N3.frac (19385384281) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G036082F00AtanH0 = N3.frac (992522915523248725839944673366758385210833374894641695880311100830768643035441689872066922215403357465202830278293236135717) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_35d5580b495155d8
  have hBridge7 : q11EdgeS002G036082F00AtanP6 = N3.frac (47251203052493077095059785271773230591809080368695464280134346685161576972162881272697172051337488245787076051478361836896444260721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_071b6bddab8771cc
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (77541537123 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77541537123 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G036082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (77541537123 : Int) * (992522915523248725839944673366758385210833374894641695880311100830768643035441689872066922215403357465202830278293236135717 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (76961752499474184044280519246134604720997370321160235274886819389858042874557037199916730369706052845306864444748943390897504821722191 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G036082F00AtanDown * q11EdgeS002G036082F00AtanH0) = N3.frac (76961752499474184044280519246134604720997370321160235274886819389858042874557037199916730369706052845306864444748943390897504821722191) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (77541537123 : Int) * (47251203052493077095059785271773230591809080368695464280134346685161576972162881272697172051337488245787076051478361836896444260721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3663930915601302855267079339555612603972403065137689870559757914914808414040189995809489252955903906612274705999333653406932103749397712245683 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G036082F00AtanDown * q11EdgeS002G036082F00AtanP6) = N3.frac (3663930915601302855267079339555612603972403065137689870559757914914808414040189995809489252955903906612274705999333653406932103749397712245683) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3663930915601302855267079339555612603972403065137689870559757914914808414040189995809489252955903906612274705999333653406932103749397712245683 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3663930915601302855267079339555612603972403065137689870559757914914808414040189995809489252955903906612274705999333653406932103749397712245683 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G036082F00AtanDown * q11EdgeS002G036082F00AtanP6) / (13 : Rat)) = N3.frac (3663930915601302855267079339555612603972403065137689870559757914914808414040189995809489252955903906612274705999333653406932103749397712245683) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((76961752499474184044280519246134604720997370321160235274886819389858042874557037199916730369706052845306864444748943390897504821722191 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3663930915601302855267079339555612603972403065137689870559757914914808414040189995809489252955903906612274705999333653406932103749397712245683 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1209533646352264414077755104623196089612459944221100609005432317874204614236598900470430613224558109823966127537162253346983047616200362636287963880082196783053 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G036082F00AtanDown * q11EdgeS002G036082F00AtanH0) - ((q11EdgeS002G036082F00AtanDown * q11EdgeS002G036082F00AtanP6) / (13 : Rat))) = N3.frac (1209533646352264414077755104623196089612459944221100609005432317874204614236598900470430613224558109823966127537162253346983047616200362636287963880082196783053) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((76961752499474184044280519246134604720997370321160235274886819389858042874557037199916730369706052845306864444748943390897504821722191 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3663930915601302855267079339555612603972403065137689870559757914914808414040189995809489252955903906612274705999333653406932103749397712245683 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1209533646352267235304560117626394645263551402042805667755792473895404945250193384872909424170854883130690903583170344798506667103113485974007850916320625958963 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G036082F00AtanDown * q11EdgeS002G036082F00AtanH0) + ((q11EdgeS002G036082F00AtanDown * q11EdgeS002G036082F00AtanP6) / (13 : Rat))) = N3.frac (1209533646352267235304560117626394645263551402042805667755792473895404945250193384872909424170854883130690903583170344798506667103113485974007850916320625958963) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((19385384281 : Int) * 1099511627776 - (77541537123 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G036082F00AtanUp - q11EdgeS002G036082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1209533646352267235304560117626394645263551402042805667755792473895404945250193384872909424170854883130690903583170344798506667103113485974007850916320625958963 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1209533646367891586798891658744459539398666199403077401459830654505455025833118370425702351099557015176523680898825278588769307250705203092282688784278608289843 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G036082F00AtanDown * q11EdgeS002G036082F00AtanH0) + ((q11EdgeS002G036082F00AtanDown * q11EdgeS002G036082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G036082F00AtanUp - q11EdgeS002G036082F00AtanDown)) = N3.frac (1209533646367891586798891658744459539398666199403077401459830654505455025833118370425702351099557015176523680898825278588769307250705203092282688784278608289843) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G036082F00AtanSeries.lo = N3.frac (1209533646352264414077755104623196089612459944221100609005432317874204614236598900470430613224558109823966127537162253346983047616200362636287963880082196783053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_37fd91b4e3be92fa
  have hBridge52 : q11EdgeS002G036082F00AtanSeries.hi = N3.frac (1209533646367891586798891658744459539398666199403077401459830654505455025833118370425702351099557015176523680898825278588769307250705203092282688784278608289843) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bcdffdb24b493bd6
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1209533646352264414077755104623196089612459944221100609005432317874204614236598900470430613224558109823966127537162253346983047616200362636287963880082196783053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1209533646352264414077755104623196089612459944221100609005432317874204614236598900470430613224558109823966127537162253346983047616200362636287963880082196783053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G036082F00AtanDown * q11EdgeS002G036082F00AtanH0) - ((q11EdgeS002G036082F00AtanDown * q11EdgeS002G036082F00AtanP6) / (13 : Rat))) = q11EdgeS002G036082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1209533646367891586798891658744459539398666199403077401459830654505455025833118370425702351099557015176523680898825278588769307250705203092282688784278608289843 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1209533646367891586798891658744459539398666199403077401459830654505455025833118370425702351099557015176523680898825278588769307250705203092282688784278608289843 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G036082F00AtanDown * q11EdgeS002G036082F00AtanH0) + ((q11EdgeS002G036082F00AtanDown * q11EdgeS002G036082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G036082F00AtanUp - q11EdgeS002G036082F00AtanDown)) = q11EdgeS002G036082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ad7e4b02ed4dc735 : q11EdgeS002G036082F00AtanShifted.lo = N3.frac (1209533646352264414077755104623196089612459944221100609005432317874204614236598900470430613224558109823966127537162253346983047616200362636287963880082196783053) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G036082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bf9dcc6793f34091 : q11EdgeS002G036082F00AtanShifted.hi = N3.frac (1209533646367891586798891658744459539398666199403077401459830654505455025833118370425702351099557015176523680898825278588769307250705203092282688784278608289843) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G036082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F00AtanShifted_exact : atanS q11EdgeS002G036082F00AtanReduced = q11EdgeS002G036082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G036082F00AtanReduced q11EdgeS002G036082F00AtanRatio q11EdgeS002G036082F00AtanIndex q11EdgeS002G036082F00AtanSeries q11EdgeS002G036082F00AtanShifted
    q11EdgeS002G036082F00AtanIndex_exact q11EdgeS002G036082F00AtanRatio_exact q11EdgeS002G036082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082F00AtanSeries.lo = N3.frac (1209533646352264414077755104623196089612459944221100609005432317874204614236598900470430613224558109823966127537162253346983047616200362636287963880082196783053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_37fd91b4e3be92fa
  have hBridge5 : q11EdgeS002G036082F00AtanSeries.hi = N3.frac (1209533646367891586798891658744459539398666199403077401459830654505455025833118370425702351099557015176523680898825278588769307250705203092282688784278608289843) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bcdffdb24b493bd6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1209533646352264414077755104623196089612459944221100609005432317874204614236598900470430613224558109823966127537162253346983047616200362636287963880082196783053 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1209533646352264414077755104623196089612459944221100609005432317874204614236598900470430613224558109823966127537162253346983047616200362636287963880082196783053 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G036082F00AtanSeries.lo) = N3.frac (1209533646352264414077755104623196089612459944221100609005432317874204614236598900470430613224558109823966127537162253346983047616200362636287963880082196783053) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1209533646367891586798891658744459539398666199403077401459830654505455025833118370425702351099557015176523680898825278588769307250705203092282688784278608289843 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1209533646367891586798891658744459539398666199403077401459830654505455025833118370425702351099557015176523680898825278588769307250705203092282688784278608289843 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G036082F00AtanSeries.hi) = N3.frac (1209533646367891586798891658744459539398666199403077401459830654505455025833118370425702351099557015176523680898825278588769307250705203092282688784278608289843) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G036082F00AtanShifted.lo = N3.frac (1209533646352264414077755104623196089612459944221100609005432317874204614236598900470430613224558109823966127537162253346983047616200362636287963880082196783053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ad7e4b02ed4dc735
  have hBridge17 : q11EdgeS002G036082F00AtanShifted.hi = N3.frac (1209533646367891586798891658744459539398666199403077401459830654505455025833118370425702351099557015176523680898825278588769307250705203092282688784278608289843) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf9dcc6793f34091
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1209533646352264414077755104623196089612459944221100609005432317874204614236598900470430613224558109823966127537162253346983047616200362636287963880082196783053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1209533646352264414077755104623196089612459944221100609005432317874204614236598900470430613224558109823966127537162253346983047616200362636287963880082196783053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G036082F00AtanSeries.lo) = q11EdgeS002G036082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1209533646367891586798891658744459539398666199403077401459830654505455025833118370425702351099557015176523680898825278588769307250705203092282688784278608289843 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1209533646367891586798891658744459539398666199403077401459830654505455025833118370425702351099557015176523680898825278588769307250705203092282688784278608289843 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G036082F00AtanSeries.hi) = q11EdgeS002G036082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G036082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c63dd4698c0eb32f : q11EdgeS002G036082F00AtanPositive.lo = N3.frac (491627153831716995254608431054487746915063590215867660544711042020970592113422207020708496819088316298879460794418802379913502445311426774990184040078002001642442135133843673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G036082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e1d4db1293ff201e : q11EdgeS002G036082F00AtanPositive.hi = N3.frac (491627153832015059921490609071982858453853669121554663205185478701274042135768087414467858981816856275089884852673797256030058226309480224471847053136528346180078558797795111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G036082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F00AtanPositive_exact : atanP q11EdgeS002G036082F00AtanMagnitude = q11EdgeS002G036082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G036082F00AtanMagnitude q11EdgeS002G036082F00AtanReduced q11EdgeS002G036082F00AtanShifted q11EdgeS002G036082F00AtanPositive
    q11EdgeS002G036082F00AtanReduced_exact q11EdgeS002G036082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082F00AtanMagnitude = N3.frac (692668525839223133969) (48849489950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (48849489950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48849489949999999999 rfl
  have hInt7 : (1 : Int) * 48849489950000000000 < (692668525839223133969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 643819035889223133968 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G036082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G036082F00AtanShifted.lo = N3.frac (1209533646352264414077755104623196089612459944221100609005432317874204614236598900470430613224558109823966127537162253346983047616200362636287963880082196783053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ad7e4b02ed4dc735
  have hBridge24 : q11EdgeS002G036082F00AtanShifted.hi = N3.frac (1209533646367891586798891658744459539398666199403077401459830654505455025833118370425702351099557015176523680898825278588769307250705203092282688784278608289843) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf9dcc6793f34091
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1209533646367891586798891658744459539398666199403077401459830654505455025833118370425702351099557015176523680898825278588769307250705203092282688784278608289843 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (491627153831716995254608431054487746915063590215867660544711042020970592113422207020708496819088316298879460794418802379913502445311426774990184040078002001642442135133843673 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G036082F00AtanShifted.hi) = N3.frac (491627153831716995254608431054487746915063590215867660544711042020970592113422207020708496819088316298879460794418802379913502445311426774990184040078002001642442135133843673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1209533646352264414077755104623196089612459944221100609005432317874204614236598900470430613224558109823966127537162253346983047616200362636287963880082196783053 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (491627153832015059921490609071982858453853669121554663205185478701274042135768087414467858981816856275089884852673797256030058226309480224471847053136528346180078558797795111 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G036082F00AtanShifted.lo) = N3.frac (491627153832015059921490609071982858453853669121554663205185478701274042135768087414467858981816856275089884852673797256030058226309480224471847053136528346180078558797795111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G036082F00AtanPositive.lo = N3.frac (491627153831716995254608431054487746915063590215867660544711042020970592113422207020708496819088316298879460794418802379913502445311426774990184040078002001642442135133843673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c63dd4698c0eb32f
  have hBridge46 : q11EdgeS002G036082F00AtanPositive.hi = N3.frac (491627153832015059921490609071982858453853669121554663205185478701274042135768087414467858981816856275089884852673797256030058226309480224471847053136528346180078558797795111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e1d4db1293ff201e
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (491627153831716995254608431054487746915063590215867660544711042020970592113422207020708496819088316298879460794418802379913502445311426774990184040078002001642442135133843673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (491627153831716995254608431054487746915063590215867660544711042020970592113422207020708496819088316298879460794418802379913502445311426774990184040078002001642442135133843673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G036082F00AtanShifted.hi) = q11EdgeS002G036082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (491627153832015059921490609071982858453853669121554663205185478701274042135768087414467858981816856275089884852673797256030058226309480224471847053136528346180078558797795111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (491627153832015059921490609071982858453853669121554663205185478701274042135768087414467858981816856275089884852673797256030058226309480224471847053136528346180078558797795111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G036082F00AtanShifted.lo) = q11EdgeS002G036082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G036082F00AtanValue_exact : atanI q11EdgeS002G036082F00AtanArgument = q11EdgeS002G036082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G036082F00AtanArgument q11EdgeS002G036082F00AtanMagnitude q11EdgeS002G036082F00AtanPositive q11EdgeS002G036082F00AtanValue
    q11EdgeS002G036082F00AtanMagnitude_exact q11EdgeS002G036082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082F00AtanArgument = N3.frac (692668525839223133969) (48849489950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (48849489950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48849489949999999999 rfl
  have hInt7 : (0 : Int) * 48849489950000000000 ≤ (692668525839223133969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 692668525839223133969 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G036082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G036082F00AtanPositive.lo = N3.frac (491627153831716995254608431054487746915063590215867660544711042020970592113422207020708496819088316298879460794418802379913502445311426774990184040078002001642442135133843673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c63dd4698c0eb32f
  have hBridge10 : q11EdgeS002G036082F00AtanPositive.hi = N3.frac (491627153832015059921490609071982858453853669121554663205185478701274042135768087414467858981816856275089884852673797256030058226309480224471847053136528346180078558797795111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e1d4db1293ff201e
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1649695459818 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (491627153831716995254608431054487746915063590215867660544711042020970592113422207020708496819088316298879460794418802379913502445311426774990184040078002001642442135133843673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 272563815017090194663384211597361055496776528520215855684396439420654398503301377615428700556770570943915296251421765017863394327536461799028807725141620728901416527748661248 rfl
  have hInt13 : (491627153831716995254608431054487746915063590215867660544711042020970592113422207020708496819088316298879460794418802379913502445311426774990184040078002001642442135133843673 : Int) * 1099511627776 < ((1649695459818 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 55102584833313606524936077055081619640109340288694929742881026525768594516806545328386635685052435186888460829746998090159253052706666045609377886554916871098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS002G036082F00AtanPositive.lo) = N3.frac (1649695459818) 1099511627776 := root129_rdn_cert (1649695459818 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1649695459820 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (491627153832015059921490609071982858453853669121554663205185478701274042135768087414467858981816856275089884852673797256030058226309480224471847053136528346180078558797795111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 272622982232821144295318617082678203511287738495995601054207025172413931313353578252774151169959237004292805491706714177713465074328416905863667551800713407319828135344603135 rfl
  have hInt17 : (491627153832015059921490609071982858453853669121554663205185478701274042135768087414467858981816856275089884852673797256030058226309480224471847053136528346180078558797795111 : Int) * 1099511627776 ≤ (1649695459820 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 55043417617582656893001671569764471625598130312915184373070440774009061706754344691041185071863769126510951589462048930309182305914710938774518059895824192680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS002G036082F00AtanPositive.hi) = N3.frac (1649695459820) 1099511627776 := root129_rup_cert (1649695459820 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G036082F00AtanValue.lo = N3.frac (824847729909) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G036082F00AtanValue.hi = N3.frac (412423864955) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1649695459818 : Int) * 549755813888 = (824847729909 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G036082F00AtanPositive.lo) = q11EdgeS002G036082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1649695459820 : Int) * 274877906944 = (412423864955 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G036082F00AtanPositive.hi) = q11EdgeS002G036082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G036082F00 : EV := ⟨⟨((533673233471 : Rat) / 1099511627776), ((133418308369 : Rat) / 274877906944)⟩, ⟨((584042207833 : Rat) / 549755813888), ((1168084415667 : Rat) / 1099511627776)⟩, ⟨((824847729909 : Rat) / 549755813888), ((412423864955 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G036082F00AtU_exact : edge q11EdgeS002G036082F00U q11EdgeS002G036082Y = q11EdgeS002G036082F00 := by
  refine q11Edge082_exact q11EdgeS002G036082F00U q11EdgeS002G036082Y q11EdgeS002G036082F00LogArgument q11EdgeS002G036082F00AtanArgument q11EdgeS002G036082F00LogValue q11EdgeS002G036082F00AtanValue q11EdgeS002G036082F00
    q11EdgeS002G036082F00LogArgument_exact q11EdgeS002G036082F00AtanArgument_exact q11EdgeS002G036082F00LogValue_exact q11EdgeS002G036082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082F00U = N3.frac (14546039042623685813349) (5040134484344442005000) := rfl
  have hBridge5 : q11EdgeS002G036082Y = N3.frac (205167857790000000) (1008026896868888401) := rfl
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
  have hInt17 : 0 < (5040134484344442005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5040134484344442004999 rfl
  have hInt18 : (0 : Int) * 5040134484344442005000 ≤ (14546039042623685813349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14546039042623685813349 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G036082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008026896868888401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008026896868888400 rfl
  have hInt22 : (0 : Int) * 1008026896868888401 ≤ (205167857790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 205167857790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G036082F00LogValue.lo = N3.frac (584042207833) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G036082F00LogValue.hi = N3.frac (1168084415667) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (584042207833 : Int) * (549755813888 : Int) = (584042207833 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F00LogValue.lo) = N3.frac (584042207833) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1168084415667 : Int) * (1099511627776 : Int) = (1168084415667 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F00LogValue.hi) = N3.frac (1168084415667) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G036082F00AtanValue.lo = N3.frac (824847729909) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G036082F00AtanValue.hi = N3.frac (412423864955) (274877906944) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((584042207833 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (34286393945 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F00LogValue.lo) - (1 : Rat)) = N3.frac (34286393945) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (554168647109150781717597913088000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14546039042623685813349 : Int) * (34286393945 : Int) * (554168647109150781717597913088000 : Int) = (99746244990949267636878310754361 : Int) * 5040134484344442005000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G036082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F00LogValue.lo) - (1 : Rat))) = N3.frac (99746244990949267636878310754361) (554168647109150781717597913088000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4329442555540240482168733696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (205167857790000000 : Int) * (824847729909 : Int) * (4329442555540240482168733696 : Int) = (1322126888659172200321171875 : Int) * 1008026896868888401 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G036082Y * q11EdgeS002G036082F00AtanValue.lo) = N3.frac (1322126888659172200321171875) (4329442555540240482168733696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (554168647109150781717597913088000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4329442555540240482168733696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (554168647109150781717597913088000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((99746244990949267636878310754361 : Int) * 4329442555540240482168733696 + (1322126888659172200321171875 : Int) * 554168647109150781717597913088000) * (554168647109150781717597913088000 : Int) = (268978486739323309277988310754361 : Int) * 554168647109150781717597913088000 * 4329442555540240482168733696 := rfl
  have hBridge57 : ((q11EdgeS002G036082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082F00AtanValue.lo)) = N3.frac (268978486739323309277988310754361) (554168647109150781717597913088000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1168084415667 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (68572787891 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F00LogValue.hi) - (1 : Rat)) = N3.frac (68572787891) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5541686471091507817175979130880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14546039042623685813349 : Int) * (68572787891 : Int) * (5541686471091507817175979130880000 : Int) = (997462449924038715411406793356959 : Int) * 5040134484344442005000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G036082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F00LogValue.hi) - (1 : Rat))) = N3.frac (997462449924038715411406793356959) (5541686471091507817175979130880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2164721277770120241084366848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (205167857790000000 : Int) * (412423864955 : Int) * (2164721277770120241084366848 : Int) = (661063444330387537105078125 : Int) * 1008026896868888401 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G036082Y * q11EdgeS002G036082F00AtanValue.hi) = N3.frac (661063444330387537105078125) (2164721277770120241084366848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5541686471091507817175979130880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2164721277770120241084366848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5541686471091507817175979130880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((997462449924038715411406793356959 : Int) * 2164721277770120241084366848 + (661063444330387537105078125 : Int) * 5541686471091507817175979130880000) * (5541686471091507817175979130880000 : Int) = (2689784867409830810400406793356959 : Int) * 5541686471091507817175979130880000 * 2164721277770120241084366848 := rfl
  have hBridge77 : ((q11EdgeS002G036082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082F00AtanValue.hi)) = N3.frac (2689784867409830810400406793356959) (5541686471091507817175979130880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (554168647109150781717597913088000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (533673233471 : Int) * 554168647109150781717597913088000 ≤ (268978486739323309277988310754361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 488568020862221383513399032283136 rfl
  have hInt80 : (268978486739323309277988310754361 : Int) * 1099511627776 < ((533673233471 : Int)+1) * 554168647109150781717597913088000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65600626246929398204198880804863 rfl
  have hBridge81 : (rdn ((q11EdgeS002G036082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082F00AtanValue.lo))) = N3.frac (533673233471) 1099511627776 := root129_rdn_cert (533673233471 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5541686471091507817175979130880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((533673233476 : Int)-1) * 5541686471091507817175979130880000 < (2689784867409830810400406793356959 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 968317842564577820628631299293183 rfl
  have hInt84 : (2689784867409830810400406793356959 : Int) * 1099511627776 ≤ (533673233476 : Int) * 5541686471091507817175979130880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4573368628526929996547347831586816 rfl
  have hBridge85 : (rup ((q11EdgeS002G036082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082F00AtanValue.hi))) = N3.frac (533673233476) 1099511627776 := root129_rup_cert (533673233476 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G036082F00.g.lo = N3.frac (533673233471) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (533673233471 : Int) * 1099511627776 = (533673233471 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G036082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082F00AtanValue.lo))) = q11EdgeS002G036082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G036082F00.g.hi = N3.frac (133418308369) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (533673233476 : Int) * 274877906944 = (133418308369 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G036082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082F00AtanValue.hi))) = q11EdgeS002G036082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G036082F00.l.lo = N3.frac (584042207833) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (584042207833 : Int) * 549755813888 = (584042207833 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F00LogValue.lo) = q11EdgeS002G036082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G036082F00.l.hi = N3.frac (1168084415667) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1168084415667 : Int) * 1099511627776 = (1168084415667 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F00LogValue.hi) = q11EdgeS002G036082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G036082F00.a.lo = N3.frac (824847729909) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (824847729909 : Int) * 549755813888 = (824847729909 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G036082F00AtanValue.lo = q11EdgeS002G036082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G036082F00.a.hi = N3.frac (412423864955) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (412423864955 : Int) * 274877906944 = (412423864955 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G036082F00AtanValue.hi = q11EdgeS002G036082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G036082F00_exact : edge (q11EdgeS002G036082X + frequencyEdge 0) q11EdgeS002G036082Y = q11EdgeS002G036082F00 := by
  rw [q11EdgeS002G036082F00U_exact]
  exact q11EdgeS002G036082F00AtU_exact

end Li2Lean.P0.Q11Data
end
