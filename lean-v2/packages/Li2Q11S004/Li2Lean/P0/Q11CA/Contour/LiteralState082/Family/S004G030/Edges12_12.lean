/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G030.Coordinates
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
def q11EdgeS004G030082F03U : Rat := ((33906751581101560621149 : Rat) / 6305973962953478005000)
def q11EdgeS004G030082F03LogArgument : Rat := ((1183911093078154851094535210132906170706080201 : Rat) / 39765307621447192390648531926018780025000000)
def q11EdgeS004G030082F03AtanArgument : Rat := ((33906751581101560621149 : Rat) / 5851776678550000000000)
theorem q11EdgeS004G030082F03U_exact : q11EdgeS004G030082X + frequencyEdge 3 = q11EdgeS004G030082F03U := by
  have hBridge1 : q11EdgeS004G030082X = N3.frac (11835842710764387603649) (6305973962953478005000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11835842710764387603649 : Int) * 2 + (7 : Int) * 6305973962953478005000) * (6305973962953478005000 : Int) = (33906751581101560621149 : Int) * 6305973962953478005000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G030082X + frequencyEdge 3) = N3.frac (33906751581101560621149) (6305973962953478005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G030082F03U = N3.frac (33906751581101560621149) (6305973962953478005000) := rfl
  have hInt9 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (33906751581101560621149 : Int) * 6305973962953478005000 = (33906751581101560621149 : Int) * 6305973962953478005000 := rfl
  have hBridge12 : (q11EdgeS004G030082X + frequencyEdge 3) = q11EdgeS004G030082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G030082F03LogArgument_exact : q11EdgeS004G030082F03U ^ 2 + q11EdgeS004G030082Y ^ 2 = q11EdgeS004G030082F03LogArgument := by
  have hBridge1 : q11EdgeS004G030082F03U = N3.frac (33906751581101560621149) (6305973962953478005000) := rfl
  have hInt2 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33906751581101560621149 : Int) * (33906751581101560621149 : Int) * (39765307621447192390648531926018780025000000 : Int) = (1149667802782533181064432710132906170706080201 : Int) * 6305973962953478005000 * 6305973962953478005000 := rfl
  have hBridge6 : (q11EdgeS004G030082F03U * q11EdgeS004G030082F03U) = N3.frac (1149667802782533181064432710132906170706080201) (39765307621447192390648531926018780025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F03U ^ 2) = (q11EdgeS004G030082F03U * q11EdgeS004G030082F03U) := pow_two q11EdgeS004G030082F03U
  have hBridge8 : (q11EdgeS004G030082F03U ^ 2) = N3.frac (1149667802782533181064432710132906170706080201) (39765307621447192390648531926018780025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082Y = N3.frac (1170355335710000000) (1261194792590695601) := rfl
  have hInt10 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1590612304857887695625941277040751201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1170355335710000000 : Int) * (1170355335710000000 : Int) * (1590612304857887695625941277040751201 : Int) = (1369731611824866801204100000000000000 : Int) * 1261194792590695601 * 1261194792590695601 := rfl
  have hBridge14 : (q11EdgeS004G030082Y * q11EdgeS004G030082Y) = N3.frac (1369731611824866801204100000000000000) (1590612304857887695625941277040751201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G030082Y ^ 2) = (q11EdgeS004G030082Y * q11EdgeS004G030082Y) := pow_two q11EdgeS004G030082Y
  have hBridge16 : (q11EdgeS004G030082Y ^ 2) = N3.frac (1369731611824866801204100000000000000) (1590612304857887695625941277040751201) := hBridge15.trans hBridge14
  have hInt17 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1590612304857887695625941277040751201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1149667802782533181064432710132906170706080201 : Int) * 1590612304857887695625941277040751201 + (1369731611824866801204100000000000000 : Int) * 39765307621447192390648531926018780025000000) * (39765307621447192390648531926018780025000000 : Int) = (1183911093078154851094535210132906170706080201 : Int) * 39765307621447192390648531926018780025000000 * 1590612304857887695625941277040751201 := rfl
  have hBridge21 : ((q11EdgeS004G030082F03U ^ 2) + (q11EdgeS004G030082Y ^ 2)) = N3.frac (1183911093078154851094535210132906170706080201) (39765307621447192390648531926018780025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G030082F03LogArgument = N3.frac (1183911093078154851094535210132906170706080201) (39765307621447192390648531926018780025000000) := rfl
  have hInt23 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1183911093078154851094535210132906170706080201 : Int) * 39765307621447192390648531926018780025000000 = (1183911093078154851094535210132906170706080201 : Int) * 39765307621447192390648531926018780025000000 := rfl
  have hBridge26 : ((q11EdgeS004G030082F03U ^ 2) + (q11EdgeS004G030082Y ^ 2)) = q11EdgeS004G030082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G030082F03AtanArgument_exact : q11EdgeS004G030082F03U / q11EdgeS004G030082Y = q11EdgeS004G030082F03AtanArgument := by
  have hBridge1 : q11EdgeS004G030082F03U = N3.frac (33906751581101560621149) (6305973962953478005000) := rfl
  have hBridge2 : q11EdgeS004G030082Y = N3.frac (1170355335710000000) (1261194792590695601) := rfl
  have hInt3 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1170355335710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (33906751581101560621149 : Int) * 1261194792590695601 * (5851776678550000000000 : Int) = (33906751581101560621149 : Int) * 6305973962953478005000 * (1170355335710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G030082F03U / q11EdgeS004G030082Y) = N3.frac (33906751581101560621149) (5851776678550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G030082F03AtanArgument = N3.frac (33906751581101560621149) (5851776678550000000000) := rfl
  have hInt10 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (33906751581101560621149 : Int) * 5851776678550000000000 = (33906751581101560621149 : Int) * 5851776678550000000000 := rfl
  have hBridge13 : (q11EdgeS004G030082F03U / q11EdgeS004G030082Y) = q11EdgeS004G030082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G030082F03LogK : Int := 5
def q11EdgeS004G030082F03LogDown : Rat := ((511486995101 : Rat) / 549755813888)
def q11EdgeS004G030082F03LogUp : Rat := ((1022973990203 : Rat) / 1099511627776)
def q11EdgeS004G030082F03LogY : Rat := ((-38268818787 : Rat) / 1061242808989)
theorem q11EdgeS004G030082F03LogK_exact : logRed q11EdgeS004G030082F03LogArgument = q11EdgeS004G030082F03LogK := by
  have hBridge1 : q11EdgeS004G030082F03LogArgument = N3.frac (1183911093078154851094535210132906170706080201) (39765307621447192390648531926018780025000000) := rfl
  have hInt2 : (39765307621447192390648531926018780025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2301560805394735859193876992557205467959801 : Int) * 1183911093078154851094535210132906170706080201 + (-68523130635385589311737249257619246773944214 : Int) * 39765307621447192390648531926018780025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G030082F03LogArgument.num = (1183911093078154851094535210132906170706080201 : Int) ∧ q11EdgeS004G030082F03LogArgument.den = (39765307621447192390648531926018780025000000 : Nat) := N3.canonical hInt2 (2301560805394735859193876992557205467959801) (-68523130635385589311737249257619246773944214) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1183911093078154851094535210132906170706080201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1183911093078154851094535210132906170706080201 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1183911093078154851094535210132906170706080201 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 39765307621447192390648531926018780025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (39765307621447192390648531926018780025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 39765307621447192390648531926018780025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1272489843886310156500753021632600960800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1183911093078154851094535210132906170706080201 : Int) * 1 * (1272489843886310156500753021632600960800000000 : Int) = (1183911093078154851094535210132906170706080201 : Int) * 39765307621447192390648531926018780025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G030082F03LogArgument / pow2z (5 : Int)) = N3.frac (1183911093078154851094535210132906170706080201) (1272489843886310156500753021632600960800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1272489843886310156500753021632600960800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1272489843886310156500753021632600960799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1183911093078154851094535210132906170706080201 : Int) * 3 ≤ (4 : Int) * 1272489843886310156500753021632600960800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1538226096310776072719406456131685331081759397 rfl
  have hBridge42 : (q11EdgeS004G030082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1272489843886310156500753021632600960800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1272489843886310156500753021632600960799999999 rfl
  have hInt45 : (2 : Int) * 1272489843886310156500753021632600960800000000 ≤ (1183911093078154851094535210132906170706080201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1006753591461844240282099587133516590518240603 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G030082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G030082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G030082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1183911093078154851094535210132906170706080201 : Int) - (Nat.log2 39765307621447192390648531926018780025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G030082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS004G030082F03LogDown_exact : rdn (q11EdgeS004G030082F03LogArgument / pow2z q11EdgeS004G030082F03LogK) = q11EdgeS004G030082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G030082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G030082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G030082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082F03LogArgument = N3.frac (1183911093078154851094535210132906170706080201) (39765307621447192390648531926018780025000000) := rfl
  have hInt10 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1272489843886310156500753021632600960800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1183911093078154851094535210132906170706080201 : Int) * 1 * (1272489843886310156500753021632600960800000000 : Int) = (1183911093078154851094535210132906170706080201 : Int) * 39765307621447192390648531926018780025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082F03LogArgument / pow2z q11EdgeS004G030082F03LogK) = N3.frac (1183911093078154851094535210132906170706080201) (1272489843886310156500753021632600960800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1272489843886310156500753021632600960800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1022973990202 : Int) * 1272489843886310156500753021632600960800000000 ≤ (1183911093078154851094535210132906170706080201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 526731075408895994167643737322182980315262976 rfl
  have hInt18 : (1183911093078154851094535210132906170706080201 : Int) * 1099511627776 < ((1022973990202 : Int)+1) * 1272489843886310156500753021632600960800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 745758768477414162333109284310417980484737023 rfl
  have hBridge19 : (rdn (q11EdgeS004G030082F03LogArgument / pow2z q11EdgeS004G030082F03LogK)) = N3.frac (1022973990202) 1099511627776 := root129_rdn_cert (1022973990202 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G030082F03LogDown = N3.frac (511486995101) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1022973990202 : Int) * 549755813888 = (511486995101 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G030082F03LogArgument / pow2z q11EdgeS004G030082F03LogK)) = q11EdgeS004G030082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G030082F03LogUp_exact : rup (q11EdgeS004G030082F03LogArgument / pow2z q11EdgeS004G030082F03LogK) = q11EdgeS004G030082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G030082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G030082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G030082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082F03LogArgument = N3.frac (1183911093078154851094535210132906170706080201) (39765307621447192390648531926018780025000000) := rfl
  have hInt10 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1272489843886310156500753021632600960800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1183911093078154851094535210132906170706080201 : Int) * 1 * (1272489843886310156500753021632600960800000000 : Int) = (1183911093078154851094535210132906170706080201 : Int) * 39765307621447192390648531926018780025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082F03LogArgument / pow2z q11EdgeS004G030082F03LogK) = N3.frac (1183911093078154851094535210132906170706080201) (1272489843886310156500753021632600960800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1272489843886310156500753021632600960800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1022973990203 : Int)-1) * 1272489843886310156500753021632600960800000000 < (1183911093078154851094535210132906170706080201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 526731075408895994167643737322182980315262975 rfl
  have hInt18 : (1183911093078154851094535210132906170706080201 : Int) * 1099511627776 ≤ (1022973990203 : Int) * 1272489843886310156500753021632600960800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 745758768477414162333109284310417980484737024 rfl
  have hBridge19 : (rup (q11EdgeS004G030082F03LogArgument / pow2z q11EdgeS004G030082F03LogK)) = N3.frac (1022973990203) 1099511627776 := root129_rup_cert (1022973990203 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G030082F03LogUp = N3.frac (1022973990203) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1022973990203 : Int) * 1099511627776 = (1022973990203 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G030082F03LogArgument / pow2z q11EdgeS004G030082F03LogK)) = q11EdgeS004G030082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G030082F03LogY_exact : logCoordinate q11EdgeS004G030082F03LogDown = q11EdgeS004G030082F03LogY := by
  have hBridge1 : q11EdgeS004G030082F03LogDown = N3.frac (511486995101) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((511486995101 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-38268818787 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G030082F03LogDown - (1 : Rat)) = N3.frac (-38268818787) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((511486995101 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1061242808989 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G030082F03LogDown + (1 : Rat)) = N3.frac (1061242808989) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1061242808989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1061242808989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-38268818787 : Int) * 549755813888 * (1061242808989 : Int) = (-38268818787 : Int) * 549755813888 * (1061242808989 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G030082F03LogDown - (1 : Rat)) / (q11EdgeS004G030082F03LogDown + (1 : Rat))) = N3.frac (-38268818787) (1061242808989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G030082F03LogDown = ((q11EdgeS004G030082F03LogDown - (1 : Rat)) / (q11EdgeS004G030082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G030082F03LogDown = N3.frac (-38268818787) (1061242808989) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G030082F03LogY = N3.frac (-38268818787) (1061242808989) := rfl
  have hInt23 : (1061242808989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1061242808989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-38268818787 : Int) * 1061242808989 = (-38268818787 : Int) * 1061242808989 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G030082F03LogDown = q11EdgeS004G030082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G030082F03LogH0 : Rat := ((697905603752878875817508764633106945614392334558686534779987844107917292153561076488879305589808516287308465800735410890732 : Rat) / 697602991368704179052062080007851747166236673918971415329522469174829806181832538571738074012538535718057805877614760321385)
def q11EdgeS004G030082F03LogH1 : Rat := ((619894577090026989305224861788555588130134386018040904142971595572852739693416035791488960359789889 : Rat) / 1858232570546744652858538469730386272651936074801322484809543802522513702229694072794598434672147555)
def q11EdgeS004G030082F03LogH2 : Rat := ((110098877484203601364185839551616700801189166475411574988685876056587935072 : Rat) / 549983033801995100740352389777978354089986275036168499567476546743938760985)
def q11EdgeS004G030082F03LogH3 : Rat := ((13966616568900451410883783317196296700278131763175 : Rat) / 97667431600678888836504958601592077751889799195357)
def q11EdgeS004G030082F03LogH4 : Rat := ((12401779818361664728585652 : Rat) / 111497393663455450781009979)
def q11EdgeS004G030082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G030082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G030082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G030082F03LogP1 : Rat := ((1464502491352244151369 : Rat) / 1126236299630863139202121)
def q11EdgeS004G030082F03LogP2 : Rat := ((2144767547176929955364239062531666984574161 : Rat) / 1268408202606219335539025436384312698076490898641)
def q11EdgeS004G030082F03LogP3 : Rat := ((3141017416212055761902556283219162503163224520405291555290176409 : Rat) / 1428527360524662599325590622799943776857107207886151946928510511023217561)
def q11EdgeS004G030082F03LogP4 : Rat := ((4600027831423344461746061220440437643670630401091465611583501526640145150730508853921 : Rat) / 1608859368438739959184881791974360409222455476018461025809128833352825716216185344410907735646881)
def q11EdgeS004G030082F03LogP5 : Rat := ((6736752219409148939531658228077028464858171000144503726786591835967472505379274560730908298877943433167849 : Rat) / 1811955821736893971563797610410004538094121230958367312544214205648908587485279320965553438993606586280669625656142234601)
def q11EdgeS004G030082F03LogP6 : Rat := ((9865990408947458738643124807179309575521036531782810350729133860786227753730104497708508839524829708938227481140054338340135281 : Rat) / 2040690419767559356085918348789404229246728485531858749615433539262424910601549822310460492946111461423395813035613408803644031857106397138788721)
theorem q11EdgeS004G030082F03LogH6_exact : hsum (q11EdgeS004G030082F03LogY ^ 2) 6 0 = q11EdgeS004G030082F03LogH6 := by
  have hBridge1 : q11EdgeS004G030082F03LogY = N3.frac (-38268818787) (1061242808989) := rfl
  have hInt2 : (1061242808989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1061242808989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1126236299630863139202121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-38268818787 : Int) * (-38268818787 : Int) * (1126236299630863139202121 : Int) = (1464502491352244151369 : Int) * 1061242808989 * 1061242808989 := rfl
  have hBridge6 : (q11EdgeS004G030082F03LogY * q11EdgeS004G030082F03LogY) = N3.frac (1464502491352244151369) (1126236299630863139202121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F03LogY ^ 2) = (q11EdgeS004G030082F03LogY * q11EdgeS004G030082F03LogY) := pow_two q11EdgeS004G030082F03LogY
  have hBridge8 : (q11EdgeS004G030082F03LogY ^ 2) = N3.frac (1464502491352244151369) (1126236299630863139202121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G030082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G030082F03LogH5_exact : hsum (q11EdgeS004G030082F03LogY ^ 2) 5 1 = q11EdgeS004G030082F03LogH5 := by
  have hBridge1 : q11EdgeS004G030082F03LogY = N3.frac (-38268818787) (1061242808989) := rfl
  have hInt2 : (1061242808989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1061242808989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1126236299630863139202121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-38268818787 : Int) * (-38268818787 : Int) * (1126236299630863139202121 : Int) = (1464502491352244151369 : Int) * 1061242808989 * 1061242808989 := rfl
  have hBridge6 : (q11EdgeS004G030082F03LogY * q11EdgeS004G030082F03LogY) = N3.frac (1464502491352244151369) (1126236299630863139202121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F03LogY ^ 2) = (q11EdgeS004G030082F03LogY * q11EdgeS004G030082F03LogY) := pow_two q11EdgeS004G030082F03LogY
  have hBridge8 : (q11EdgeS004G030082F03LogY ^ 2) = N3.frac (1464502491352244151369) (1126236299630863139202121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1126236299630863139202121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1464502491352244151369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1126236299630863139202121 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G030082F03LogY ^ 2) * q11EdgeS004G030082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G030082F03LogY ^ 2) * q11EdgeS004G030082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G030082F03LogY ^ 2) * q11EdgeS004G030082F03LogH6)) = q11EdgeS004G030082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082F03LogY ^ 2) 5 0 q11EdgeS004G030082F03LogH6 q11EdgeS004G030082F03LogH5 q11EdgeS004G030082F03LogH6_exact hBridge32
theorem q11EdgeS004G030082F03LogH4_exact : hsum (q11EdgeS004G030082F03LogY ^ 2) 4 2 = q11EdgeS004G030082F03LogH4 := by
  have hBridge1 : q11EdgeS004G030082F03LogY = N3.frac (-38268818787) (1061242808989) := rfl
  have hInt2 : (1061242808989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1061242808989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1126236299630863139202121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-38268818787 : Int) * (-38268818787 : Int) * (1126236299630863139202121 : Int) = (1464502491352244151369 : Int) * 1061242808989 * 1061242808989 := rfl
  have hBridge6 : (q11EdgeS004G030082F03LogY * q11EdgeS004G030082F03LogY) = N3.frac (1464502491352244151369) (1126236299630863139202121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F03LogY ^ 2) = (q11EdgeS004G030082F03LogY * q11EdgeS004G030082F03LogY) := pow_two q11EdgeS004G030082F03LogY
  have hBridge8 : (q11EdgeS004G030082F03LogY ^ 2) = N3.frac (1464502491352244151369) (1126236299630863139202121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082F03LogH4 = N3.frac (12401779818361664728585652) (111497393663455450781009979) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1126236299630863139202121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12388599295939494531223331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1464502491352244151369 : Int) * (1 : Int) * (12388599295939494531223331 : Int) = (1464502491352244151369 : Int) * 1126236299630863139202121 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G030082F03LogY ^ 2) * q11EdgeS004G030082F03LogH5) = N3.frac (1464502491352244151369) (12388599295939494531223331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12388599295939494531223331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (111497393663455450781009979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12388599295939494531223331 + (1464502491352244151369 : Int) * 9) * (111497393663455450781009979 : Int) = (12401779818361664728585652 : Int) * 9 * 12388599295939494531223331 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G030082F03LogY ^ 2) * q11EdgeS004G030082F03LogH5)) = N3.frac (12401779818361664728585652) (111497393663455450781009979) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (111497393663455450781009979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (111497393663455450781009979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12401779818361664728585652 : Int) * 111497393663455450781009979 = (12401779818361664728585652 : Int) * 111497393663455450781009979 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G030082F03LogY ^ 2) * q11EdgeS004G030082F03LogH5)) = q11EdgeS004G030082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082F03LogY ^ 2) 4 1 q11EdgeS004G030082F03LogH5 q11EdgeS004G030082F03LogH4 q11EdgeS004G030082F03LogH5_exact hBridge32
theorem q11EdgeS004G030082F03LogH3_exact : hsum (q11EdgeS004G030082F03LogY ^ 2) 3 3 = q11EdgeS004G030082F03LogH3 := by
  have hBridge1 : q11EdgeS004G030082F03LogY = N3.frac (-38268818787) (1061242808989) := rfl
  have hInt2 : (1061242808989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1061242808989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1126236299630863139202121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-38268818787 : Int) * (-38268818787 : Int) * (1126236299630863139202121 : Int) = (1464502491352244151369 : Int) * 1061242808989 * 1061242808989 := rfl
  have hBridge6 : (q11EdgeS004G030082F03LogY * q11EdgeS004G030082F03LogY) = N3.frac (1464502491352244151369) (1126236299630863139202121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F03LogY ^ 2) = (q11EdgeS004G030082F03LogY * q11EdgeS004G030082F03LogY) := pow_two q11EdgeS004G030082F03LogY
  have hBridge8 : (q11EdgeS004G030082F03LogY ^ 2) = N3.frac (1464502491352244151369) (1126236299630863139202121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082F03LogH3 = N3.frac (13966616568900451410883783317196296700278131763175) (97667431600678888836504958601592077751889799195357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082F03LogH4 = N3.frac (12401779818361664728585652) (111497393663455450781009979) := rfl
  have hInt19 : (1126236299630863139202121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (111497393663455450781009979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13952490228668412690929279800227439678841399885051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1464502491352244151369 : Int) * (12401779818361664728585652 : Int) * (13952490228668412690929279800227439678841399885051 : Int) = (2018048604576959993500502424122431633818839732 : Int) * 1126236299630863139202121 * 111497393663455450781009979 := rfl
  have hBridge23 : ((q11EdgeS004G030082F03LogY ^ 2) * q11EdgeS004G030082F03LogH4) = N3.frac (2018048604576959993500502424122431633818839732) (13952490228668412690929279800227439678841399885051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13952490228668412690929279800227439678841399885051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (97667431600678888836504958601592077751889799195357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13952490228668412690929279800227439678841399885051 + (2018048604576959993500502424122431633818839732 : Int) * 7) * (97667431600678888836504958601592077751889799195357 : Int) = (13966616568900451410883783317196296700278131763175 : Int) * 7 * 13952490228668412690929279800227439678841399885051 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G030082F03LogY ^ 2) * q11EdgeS004G030082F03LogH4)) = N3.frac (13966616568900451410883783317196296700278131763175) (97667431600678888836504958601592077751889799195357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (97667431600678888836504958601592077751889799195357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (97667431600678888836504958601592077751889799195357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13966616568900451410883783317196296700278131763175 : Int) * 97667431600678888836504958601592077751889799195357 = (13966616568900451410883783317196296700278131763175 : Int) * 97667431600678888836504958601592077751889799195357 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G030082F03LogY ^ 2) * q11EdgeS004G030082F03LogH4)) = q11EdgeS004G030082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082F03LogY ^ 2) 3 2 q11EdgeS004G030082F03LogH4 q11EdgeS004G030082F03LogH3 q11EdgeS004G030082F03LogH4_exact hBridge32
theorem q11EdgeS004G030082F03LogH2_exact : hsum (q11EdgeS004G030082F03LogY ^ 2) 2 4 = q11EdgeS004G030082F03LogH2 := by
  have hBridge1 : q11EdgeS004G030082F03LogY = N3.frac (-38268818787) (1061242808989) := rfl
  have hInt2 : (1061242808989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1061242808989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1126236299630863139202121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-38268818787 : Int) * (-38268818787 : Int) * (1126236299630863139202121 : Int) = (1464502491352244151369 : Int) * 1061242808989 * 1061242808989 := rfl
  have hBridge6 : (q11EdgeS004G030082F03LogY * q11EdgeS004G030082F03LogY) = N3.frac (1464502491352244151369) (1126236299630863139202121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F03LogY ^ 2) = (q11EdgeS004G030082F03LogY * q11EdgeS004G030082F03LogY) := pow_two q11EdgeS004G030082F03LogY
  have hBridge8 : (q11EdgeS004G030082F03LogY ^ 2) = N3.frac (1464502491352244151369) (1126236299630863139202121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082F03LogH2 = N3.frac (110098877484203601364185839551616700801189166475411574988685876056587935072) (549983033801995100740352389777978354089986275036168499567476546743938760985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082F03LogH3 = N3.frac (13966616568900451410883783317196296700278131763175) (97667431600678888836504958601592077751889799195357) := rfl
  have hInt19 : (1126236299630863139202121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (97667431600678888836504958601592077751889799195357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (109996606760399020148070477955595670817997255007233699913495309348787752197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1464502491352244151369 : Int) * (13966616568900451410883783317196296700278131763175 : Int) * (109996606760399020148070477955595670817997255007233699913495309348787752197 : Int) = (20454144760916243223072319204205996638382293635575015038113341560036575 : Int) * 1126236299630863139202121 * 97667431600678888836504958601592077751889799195357 := rfl
  have hBridge23 : ((q11EdgeS004G030082F03LogY ^ 2) * q11EdgeS004G030082F03LogH3) = N3.frac (20454144760916243223072319204205996638382293635575015038113341560036575) (109996606760399020148070477955595670817997255007233699913495309348787752197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (109996606760399020148070477955595670817997255007233699913495309348787752197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549983033801995100740352389777978354089986275036168499567476546743938760985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 109996606760399020148070477955595670817997255007233699913495309348787752197 + (20454144760916243223072319204205996638382293635575015038113341560036575 : Int) * 5) * (549983033801995100740352389777978354089986275036168499567476546743938760985 : Int) = (110098877484203601364185839551616700801189166475411574988685876056587935072 : Int) * 5 * 109996606760399020148070477955595670817997255007233699913495309348787752197 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G030082F03LogY ^ 2) * q11EdgeS004G030082F03LogH3)) = N3.frac (110098877484203601364185839551616700801189166475411574988685876056587935072) (549983033801995100740352389777978354089986275036168499567476546743938760985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (549983033801995100740352389777978354089986275036168499567476546743938760985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549983033801995100740352389777978354089986275036168499567476546743938760985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (110098877484203601364185839551616700801189166475411574988685876056587935072 : Int) * 549983033801995100740352389777978354089986275036168499567476546743938760985 = (110098877484203601364185839551616700801189166475411574988685876056587935072 : Int) * 549983033801995100740352389777978354089986275036168499567476546743938760985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G030082F03LogY ^ 2) * q11EdgeS004G030082F03LogH3)) = q11EdgeS004G030082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082F03LogY ^ 2) 2 3 q11EdgeS004G030082F03LogH3 q11EdgeS004G030082F03LogH2 q11EdgeS004G030082F03LogH3_exact hBridge32
theorem q11EdgeS004G030082F03LogH1_exact : hsum (q11EdgeS004G030082F03LogY ^ 2) 1 5 = q11EdgeS004G030082F03LogH1 := by
  have hBridge1 : q11EdgeS004G030082F03LogY = N3.frac (-38268818787) (1061242808989) := rfl
  have hInt2 : (1061242808989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1061242808989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1126236299630863139202121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-38268818787 : Int) * (-38268818787 : Int) * (1126236299630863139202121 : Int) = (1464502491352244151369 : Int) * 1061242808989 * 1061242808989 := rfl
  have hBridge6 : (q11EdgeS004G030082F03LogY * q11EdgeS004G030082F03LogY) = N3.frac (1464502491352244151369) (1126236299630863139202121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F03LogY ^ 2) = (q11EdgeS004G030082F03LogY * q11EdgeS004G030082F03LogY) := pow_two q11EdgeS004G030082F03LogY
  have hBridge8 : (q11EdgeS004G030082F03LogY ^ 2) = N3.frac (1464502491352244151369) (1126236299630863139202121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082F03LogH1 = N3.frac (619894577090026989305224861788555588130134386018040904142971595572852739693416035791488960359789889) (1858232570546744652858538469730386272651936074801322484809543802522513702229694072794598434672147555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082F03LogH2 = N3.frac (110098877484203601364185839551616700801189166475411574988685876056587935072) (549983033801995100740352389777978354089986275036168499567476546743938760985) := rfl
  have hInt19 : (1126236299630863139202121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (549983033801995100740352389777978354089986275036168499567476546743938760985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (619410856848914884286179489910128757550645358267107494936514600840837900743231357598199478224049185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1464502491352244151369 : Int) * (110098877484203601364185839551616700801189166475411574988685876056587935072 : Int) * (619410856848914884286179489910128757550645358267107494936514600840837900743231357598199478224049185 : Int) = (161240080370701673015123959475610193163009250311136402152331577338279650061559397763160711913568 : Int) * 1126236299630863139202121 * 549983033801995100740352389777978354089986275036168499567476546743938760985 := rfl
  have hBridge23 : ((q11EdgeS004G030082F03LogY ^ 2) * q11EdgeS004G030082F03LogH2) = N3.frac (161240080370701673015123959475610193163009250311136402152331577338279650061559397763160711913568) (619410856848914884286179489910128757550645358267107494936514600840837900743231357598199478224049185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (619410856848914884286179489910128757550645358267107494936514600840837900743231357598199478224049185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1858232570546744652858538469730386272651936074801322484809543802522513702229694072794598434672147555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 619410856848914884286179489910128757550645358267107494936514600840837900743231357598199478224049185 + (161240080370701673015123959475610193163009250311136402152331577338279650061559397763160711913568 : Int) * 3) * (1858232570546744652858538469730386272651936074801322484809543802522513702229694072794598434672147555 : Int) = (619894577090026989305224861788555588130134386018040904142971595572852739693416035791488960359789889 : Int) * 3 * 619410856848914884286179489910128757550645358267107494936514600840837900743231357598199478224049185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G030082F03LogY ^ 2) * q11EdgeS004G030082F03LogH2)) = N3.frac (619894577090026989305224861788555588130134386018040904142971595572852739693416035791488960359789889) (1858232570546744652858538469730386272651936074801322484809543802522513702229694072794598434672147555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1858232570546744652858538469730386272651936074801322484809543802522513702229694072794598434672147555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1858232570546744652858538469730386272651936074801322484809543802522513702229694072794598434672147555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (619894577090026989305224861788555588130134386018040904142971595572852739693416035791488960359789889 : Int) * 1858232570546744652858538469730386272651936074801322484809543802522513702229694072794598434672147555 = (619894577090026989305224861788555588130134386018040904142971595572852739693416035791488960359789889 : Int) * 1858232570546744652858538469730386272651936074801322484809543802522513702229694072794598434672147555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G030082F03LogY ^ 2) * q11EdgeS004G030082F03LogH2)) = q11EdgeS004G030082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082F03LogY ^ 2) 1 4 q11EdgeS004G030082F03LogH2 q11EdgeS004G030082F03LogH1 q11EdgeS004G030082F03LogH2_exact hBridge32
theorem q11EdgeS004G030082F03LogH0_exact : hsum (q11EdgeS004G030082F03LogY ^ 2) 0 6 = q11EdgeS004G030082F03LogH0 := by
  have hBridge1 : q11EdgeS004G030082F03LogY = N3.frac (-38268818787) (1061242808989) := rfl
  have hInt2 : (1061242808989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1061242808989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1126236299630863139202121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-38268818787 : Int) * (-38268818787 : Int) * (1126236299630863139202121 : Int) = (1464502491352244151369 : Int) * 1061242808989 * 1061242808989 := rfl
  have hBridge6 : (q11EdgeS004G030082F03LogY * q11EdgeS004G030082F03LogY) = N3.frac (1464502491352244151369) (1126236299630863139202121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F03LogY ^ 2) = (q11EdgeS004G030082F03LogY * q11EdgeS004G030082F03LogY) := pow_two q11EdgeS004G030082F03LogY
  have hBridge8 : (q11EdgeS004G030082F03LogY ^ 2) = N3.frac (1464502491352244151369) (1126236299630863139202121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082F03LogH0 = N3.frac (697905603752878875817508764633106945614392334558686534779987844107917292153561076488879305589808516287308465800735410890732) (697602991368704179052062080007851747166236673918971415329522469174829806181832538571738074012538535718057805877614760321385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082F03LogH1 = N3.frac (619894577090026989305224861788555588130134386018040904142971595572852739693416035791488960359789889) (1858232570546744652858538469730386272651936074801322484809543802522513702229694072794598434672147555) := rfl
  have hInt19 : (1126236299630863139202121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1858232570546744652858538469730386272651936074801322484809543802522513702229694072794598434672147555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (697602991368704179052062080007851747166236673918971415329522469174829806181832538571738074012538535718057805877614760321385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1464502491352244151369 : Int) * (619894577090026989305224861788555588130134386018040904142971595572852739693416035791488960359789889 : Int) * (697602991368704179052062080007851747166236673918971415329522469174829806181832538571738074012538535718057805877614760321385 : Int) = (302612384174696765446684625255198448155660639715119450465374933087485971728537917141231577269980569250659923120650569347 : Int) * 1126236299630863139202121 * 1858232570546744652858538469730386272651936074801322484809543802522513702229694072794598434672147555 := rfl
  have hBridge23 : ((q11EdgeS004G030082F03LogY ^ 2) * q11EdgeS004G030082F03LogH1) = N3.frac (302612384174696765446684625255198448155660639715119450465374933087485971728537917141231577269980569250659923120650569347) (697602991368704179052062080007851747166236673918971415329522469174829806181832538571738074012538535718057805877614760321385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (697602991368704179052062080007851747166236673918971415329522469174829806181832538571738074012538535718057805877614760321385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (697602991368704179052062080007851747166236673918971415329522469174829806181832538571738074012538535718057805877614760321385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 697602991368704179052062080007851747166236673918971415329522469174829806181832538571738074012538535718057805877614760321385 + (302612384174696765446684625255198448155660639715119450465374933087485971728537917141231577269980569250659923120650569347 : Int) * 1) * (697602991368704179052062080007851747166236673918971415329522469174829806181832538571738074012538535718057805877614760321385 : Int) = (697905603752878875817508764633106945614392334558686534779987844107917292153561076488879305589808516287308465800735410890732 : Int) * 1 * 697602991368704179052062080007851747166236673918971415329522469174829806181832538571738074012538535718057805877614760321385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G030082F03LogY ^ 2) * q11EdgeS004G030082F03LogH1)) = N3.frac (697905603752878875817508764633106945614392334558686534779987844107917292153561076488879305589808516287308465800735410890732) (697602991368704179052062080007851747166236673918971415329522469174829806181832538571738074012538535718057805877614760321385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (697602991368704179052062080007851747166236673918971415329522469174829806181832538571738074012538535718057805877614760321385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (697602991368704179052062080007851747166236673918971415329522469174829806181832538571738074012538535718057805877614760321385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (697905603752878875817508764633106945614392334558686534779987844107917292153561076488879305589808516287308465800735410890732 : Int) * 697602991368704179052062080007851747166236673918971415329522469174829806181832538571738074012538535718057805877614760321385 = (697905603752878875817508764633106945614392334558686534779987844107917292153561076488879305589808516287308465800735410890732 : Int) * 697602991368704179052062080007851747166236673918971415329522469174829806181832538571738074012538535718057805877614760321385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G030082F03LogY ^ 2) * q11EdgeS004G030082F03LogH1)) = q11EdgeS004G030082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082F03LogY ^ 2) 0 5 q11EdgeS004G030082F03LogH1 q11EdgeS004G030082F03LogH0 q11EdgeS004G030082F03LogH1_exact hBridge32
theorem q11EdgeS004G030082F03LogP0_exact : (q11EdgeS004G030082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G030082F03LogP0 := by
  have hBridge1 : q11EdgeS004G030082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G030082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G030082F03LogP1_exact : (q11EdgeS004G030082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G030082F03LogP1 := by
  have hBridge1 : q11EdgeS004G030082F03LogP1 = N3.frac (1464502491352244151369) (1126236299630863139202121) := rfl
  have hBridge2 : q11EdgeS004G030082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G030082F03LogY = N3.frac (-38268818787) (1061242808989) := rfl
  have hInt4 : (1061242808989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1061242808989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1126236299630863139202121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-38268818787 : Int) * (-38268818787 : Int) * (1126236299630863139202121 : Int) = (1464502491352244151369 : Int) * 1061242808989 * 1061242808989 := rfl
  have hBridge8 : (q11EdgeS004G030082F03LogY * q11EdgeS004G030082F03LogY) = N3.frac (1464502491352244151369) (1126236299630863139202121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082F03LogY ^ 2) = (q11EdgeS004G030082F03LogY * q11EdgeS004G030082F03LogY) := pow_two q11EdgeS004G030082F03LogY
  have hBridge10 : (q11EdgeS004G030082F03LogY ^ 2) = N3.frac (1464502491352244151369) (1126236299630863139202121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1126236299630863139202121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1126236299630863139202121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1464502491352244151369 : Int) * (1126236299630863139202121 : Int) = (1464502491352244151369 : Int) * 1 * 1126236299630863139202121 := rfl
  have hBridge15 : (q11EdgeS004G030082F03LogP0 * (q11EdgeS004G030082F03LogY ^ 2)) = N3.frac (1464502491352244151369) (1126236299630863139202121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1126236299630863139202121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1126236299630863139202121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1464502491352244151369 : Int) * 1126236299630863139202121 = (1464502491352244151369 : Int) * 1126236299630863139202121 := rfl
  have hBridge19 : (q11EdgeS004G030082F03LogP0 * (q11EdgeS004G030082F03LogY ^ 2)) = q11EdgeS004G030082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082F03LogY ^ 2) 0 q11EdgeS004G030082F03LogP0 q11EdgeS004G030082F03LogP1 q11EdgeS004G030082F03LogP0_exact hBridge19
theorem q11EdgeS004G030082F03LogP2_exact : (q11EdgeS004G030082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G030082F03LogP2 := by
  have hBridge1 : q11EdgeS004G030082F03LogP2 = N3.frac (2144767547176929955364239062531666984574161) (1268408202606219335539025436384312698076490898641) := rfl
  have hBridge2 : q11EdgeS004G030082F03LogP1 = N3.frac (1464502491352244151369) (1126236299630863139202121) := rfl
  have hBridge3 : q11EdgeS004G030082F03LogY = N3.frac (-38268818787) (1061242808989) := rfl
  have hInt4 : (1061242808989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1061242808989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1126236299630863139202121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-38268818787 : Int) * (-38268818787 : Int) * (1126236299630863139202121 : Int) = (1464502491352244151369 : Int) * 1061242808989 * 1061242808989 := rfl
  have hBridge8 : (q11EdgeS004G030082F03LogY * q11EdgeS004G030082F03LogY) = N3.frac (1464502491352244151369) (1126236299630863139202121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082F03LogY ^ 2) = (q11EdgeS004G030082F03LogY * q11EdgeS004G030082F03LogY) := pow_two q11EdgeS004G030082F03LogY
  have hBridge10 : (q11EdgeS004G030082F03LogY ^ 2) = N3.frac (1464502491352244151369) (1126236299630863139202121) := hBridge9.trans hBridge8
  have hInt11 : (1126236299630863139202121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1126236299630863139202121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1268408202606219335539025436384312698076490898641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1464502491352244151369 : Int) * (1464502491352244151369 : Int) * (1268408202606219335539025436384312698076490898641 : Int) = (2144767547176929955364239062531666984574161 : Int) * 1126236299630863139202121 * 1126236299630863139202121 := rfl
  have hBridge15 : (q11EdgeS004G030082F03LogP1 * (q11EdgeS004G030082F03LogY ^ 2)) = N3.frac (2144767547176929955364239062531666984574161) (1268408202606219335539025436384312698076490898641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1268408202606219335539025436384312698076490898641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1268408202606219335539025436384312698076490898641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2144767547176929955364239062531666984574161 : Int) * 1268408202606219335539025436384312698076490898641 = (2144767547176929955364239062531666984574161 : Int) * 1268408202606219335539025436384312698076490898641 := rfl
  have hBridge19 : (q11EdgeS004G030082F03LogP1 * (q11EdgeS004G030082F03LogY ^ 2)) = q11EdgeS004G030082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082F03LogY ^ 2) 1 q11EdgeS004G030082F03LogP1 q11EdgeS004G030082F03LogP2 q11EdgeS004G030082F03LogP1_exact hBridge19
theorem q11EdgeS004G030082F03LogP3_exact : (q11EdgeS004G030082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G030082F03LogP3 := by
  have hBridge1 : q11EdgeS004G030082F03LogP3 = N3.frac (3141017416212055761902556283219162503163224520405291555290176409) (1428527360524662599325590622799943776857107207886151946928510511023217561) := rfl
  have hBridge2 : q11EdgeS004G030082F03LogP2 = N3.frac (2144767547176929955364239062531666984574161) (1268408202606219335539025436384312698076490898641) := rfl
  have hBridge3 : q11EdgeS004G030082F03LogY = N3.frac (-38268818787) (1061242808989) := rfl
  have hInt4 : (1061242808989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1061242808989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1126236299630863139202121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-38268818787 : Int) * (-38268818787 : Int) * (1126236299630863139202121 : Int) = (1464502491352244151369 : Int) * 1061242808989 * 1061242808989 := rfl
  have hBridge8 : (q11EdgeS004G030082F03LogY * q11EdgeS004G030082F03LogY) = N3.frac (1464502491352244151369) (1126236299630863139202121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082F03LogY ^ 2) = (q11EdgeS004G030082F03LogY * q11EdgeS004G030082F03LogY) := pow_two q11EdgeS004G030082F03LogY
  have hBridge10 : (q11EdgeS004G030082F03LogY ^ 2) = N3.frac (1464502491352244151369) (1126236299630863139202121) := hBridge9.trans hBridge8
  have hInt11 : (1268408202606219335539025436384312698076490898641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1126236299630863139202121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1428527360524662599325590622799943776857107207886151946928510511023217561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2144767547176929955364239062531666984574161 : Int) * (1464502491352244151369 : Int) * (1428527360524662599325590622799943776857107207886151946928510511023217561 : Int) = (3141017416212055761902556283219162503163224520405291555290176409 : Int) * 1268408202606219335539025436384312698076490898641 * 1126236299630863139202121 := rfl
  have hBridge15 : (q11EdgeS004G030082F03LogP2 * (q11EdgeS004G030082F03LogY ^ 2)) = N3.frac (3141017416212055761902556283219162503163224520405291555290176409) (1428527360524662599325590622799943776857107207886151946928510511023217561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1428527360524662599325590622799943776857107207886151946928510511023217561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1428527360524662599325590622799943776857107207886151946928510511023217561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3141017416212055761902556283219162503163224520405291555290176409 : Int) * 1428527360524662599325590622799943776857107207886151946928510511023217561 = (3141017416212055761902556283219162503163224520405291555290176409 : Int) * 1428527360524662599325590622799943776857107207886151946928510511023217561 := rfl
  have hBridge19 : (q11EdgeS004G030082F03LogP2 * (q11EdgeS004G030082F03LogY ^ 2)) = q11EdgeS004G030082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082F03LogY ^ 2) 2 q11EdgeS004G030082F03LogP2 q11EdgeS004G030082F03LogP3 q11EdgeS004G030082F03LogP2_exact hBridge19
theorem q11EdgeS004G030082F03LogP4_exact : (q11EdgeS004G030082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G030082F03LogP4 := by
  have hBridge1 : q11EdgeS004G030082F03LogP4 = N3.frac (4600027831423344461746061220440437643670630401091465611583501526640145150730508853921) (1608859368438739959184881791974360409222455476018461025809128833352825716216185344410907735646881) := rfl
  have hBridge2 : q11EdgeS004G030082F03LogP3 = N3.frac (3141017416212055761902556283219162503163224520405291555290176409) (1428527360524662599325590622799943776857107207886151946928510511023217561) := rfl
  have hBridge3 : q11EdgeS004G030082F03LogY = N3.frac (-38268818787) (1061242808989) := rfl
  have hInt4 : (1061242808989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1061242808989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1126236299630863139202121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-38268818787 : Int) * (-38268818787 : Int) * (1126236299630863139202121 : Int) = (1464502491352244151369 : Int) * 1061242808989 * 1061242808989 := rfl
  have hBridge8 : (q11EdgeS004G030082F03LogY * q11EdgeS004G030082F03LogY) = N3.frac (1464502491352244151369) (1126236299630863139202121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082F03LogY ^ 2) = (q11EdgeS004G030082F03LogY * q11EdgeS004G030082F03LogY) := pow_two q11EdgeS004G030082F03LogY
  have hBridge10 : (q11EdgeS004G030082F03LogY ^ 2) = N3.frac (1464502491352244151369) (1126236299630863139202121) := hBridge9.trans hBridge8
  have hInt11 : (1428527360524662599325590622799943776857107207886151946928510511023217561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1126236299630863139202121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1608859368438739959184881791974360409222455476018461025809128833352825716216185344410907735646881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3141017416212055761902556283219162503163224520405291555290176409 : Int) * (1464502491352244151369 : Int) * (1608859368438739959184881791974360409222455476018461025809128833352825716216185344410907735646881 : Int) = (4600027831423344461746061220440437643670630401091465611583501526640145150730508853921 : Int) * 1428527360524662599325590622799943776857107207886151946928510511023217561 * 1126236299630863139202121 := rfl
  have hBridge15 : (q11EdgeS004G030082F03LogP3 * (q11EdgeS004G030082F03LogY ^ 2)) = N3.frac (4600027831423344461746061220440437643670630401091465611583501526640145150730508853921) (1608859368438739959184881791974360409222455476018461025809128833352825716216185344410907735646881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1608859368438739959184881791974360409222455476018461025809128833352825716216185344410907735646881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1608859368438739959184881791974360409222455476018461025809128833352825716216185344410907735646881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4600027831423344461746061220440437643670630401091465611583501526640145150730508853921 : Int) * 1608859368438739959184881791974360409222455476018461025809128833352825716216185344410907735646881 = (4600027831423344461746061220440437643670630401091465611583501526640145150730508853921 : Int) * 1608859368438739959184881791974360409222455476018461025809128833352825716216185344410907735646881 := rfl
  have hBridge19 : (q11EdgeS004G030082F03LogP3 * (q11EdgeS004G030082F03LogY ^ 2)) = q11EdgeS004G030082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082F03LogY ^ 2) 3 q11EdgeS004G030082F03LogP3 q11EdgeS004G030082F03LogP4 q11EdgeS004G030082F03LogP3_exact hBridge19
theorem q11EdgeS004G030082F03LogP5_exact : (q11EdgeS004G030082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G030082F03LogP5 := by
  have hBridge1 : q11EdgeS004G030082F03LogP5 = N3.frac (6736752219409148939531658228077028464858171000144503726786591835967472505379274560730908298877943433167849) (1811955821736893971563797610410004538094121230958367312544214205648908587485279320965553438993606586280669625656142234601) := rfl
  have hBridge2 : q11EdgeS004G030082F03LogP4 = N3.frac (4600027831423344461746061220440437643670630401091465611583501526640145150730508853921) (1608859368438739959184881791974360409222455476018461025809128833352825716216185344410907735646881) := rfl
  have hBridge3 : q11EdgeS004G030082F03LogY = N3.frac (-38268818787) (1061242808989) := rfl
  have hInt4 : (1061242808989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1061242808989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1126236299630863139202121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-38268818787 : Int) * (-38268818787 : Int) * (1126236299630863139202121 : Int) = (1464502491352244151369 : Int) * 1061242808989 * 1061242808989 := rfl
  have hBridge8 : (q11EdgeS004G030082F03LogY * q11EdgeS004G030082F03LogY) = N3.frac (1464502491352244151369) (1126236299630863139202121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082F03LogY ^ 2) = (q11EdgeS004G030082F03LogY * q11EdgeS004G030082F03LogY) := pow_two q11EdgeS004G030082F03LogY
  have hBridge10 : (q11EdgeS004G030082F03LogY ^ 2) = N3.frac (1464502491352244151369) (1126236299630863139202121) := hBridge9.trans hBridge8
  have hInt11 : (1608859368438739959184881791974360409222455476018461025809128833352825716216185344410907735646881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1126236299630863139202121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1811955821736893971563797610410004538094121230958367312544214205648908587485279320965553438993606586280669625656142234601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4600027831423344461746061220440437643670630401091465611583501526640145150730508853921 : Int) * (1464502491352244151369 : Int) * (1811955821736893971563797610410004538094121230958367312544214205648908587485279320965553438993606586280669625656142234601 : Int) = (6736752219409148939531658228077028464858171000144503726786591835967472505379274560730908298877943433167849 : Int) * 1608859368438739959184881791974360409222455476018461025809128833352825716216185344410907735646881 * 1126236299630863139202121 := rfl
  have hBridge15 : (q11EdgeS004G030082F03LogP4 * (q11EdgeS004G030082F03LogY ^ 2)) = N3.frac (6736752219409148939531658228077028464858171000144503726786591835967472505379274560730908298877943433167849) (1811955821736893971563797610410004538094121230958367312544214205648908587485279320965553438993606586280669625656142234601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1811955821736893971563797610410004538094121230958367312544214205648908587485279320965553438993606586280669625656142234601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1811955821736893971563797610410004538094121230958367312544214205648908587485279320965553438993606586280669625656142234601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6736752219409148939531658228077028464858171000144503726786591835967472505379274560730908298877943433167849 : Int) * 1811955821736893971563797610410004538094121230958367312544214205648908587485279320965553438993606586280669625656142234601 = (6736752219409148939531658228077028464858171000144503726786591835967472505379274560730908298877943433167849 : Int) * 1811955821736893971563797610410004538094121230958367312544214205648908587485279320965553438993606586280669625656142234601 := rfl
  have hBridge19 : (q11EdgeS004G030082F03LogP4 * (q11EdgeS004G030082F03LogY ^ 2)) = q11EdgeS004G030082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082F03LogY ^ 2) 4 q11EdgeS004G030082F03LogP4 q11EdgeS004G030082F03LogP5 q11EdgeS004G030082F03LogP4_exact hBridge19
theorem q11EdgeS004G030082F03LogP6_exact : (q11EdgeS004G030082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G030082F03LogP6 := by
  have hBridge1 : q11EdgeS004G030082F03LogP6 = N3.frac (9865990408947458738643124807179309575521036531782810350729133860786227753730104497708508839524829708938227481140054338340135281) (2040690419767559356085918348789404229246728485531858749615433539262424910601549822310460492946111461423395813035613408803644031857106397138788721) := rfl
  have hBridge2 : q11EdgeS004G030082F03LogP5 = N3.frac (6736752219409148939531658228077028464858171000144503726786591835967472505379274560730908298877943433167849) (1811955821736893971563797610410004538094121230958367312544214205648908587485279320965553438993606586280669625656142234601) := rfl
  have hBridge3 : q11EdgeS004G030082F03LogY = N3.frac (-38268818787) (1061242808989) := rfl
  have hInt4 : (1061242808989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1061242808989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1126236299630863139202121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-38268818787 : Int) * (-38268818787 : Int) * (1126236299630863139202121 : Int) = (1464502491352244151369 : Int) * 1061242808989 * 1061242808989 := rfl
  have hBridge8 : (q11EdgeS004G030082F03LogY * q11EdgeS004G030082F03LogY) = N3.frac (1464502491352244151369) (1126236299630863139202121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082F03LogY ^ 2) = (q11EdgeS004G030082F03LogY * q11EdgeS004G030082F03LogY) := pow_two q11EdgeS004G030082F03LogY
  have hBridge10 : (q11EdgeS004G030082F03LogY ^ 2) = N3.frac (1464502491352244151369) (1126236299630863139202121) := hBridge9.trans hBridge8
  have hInt11 : (1811955821736893971563797610410004538094121230958367312544214205648908587485279320965553438993606586280669625656142234601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1126236299630863139202121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2040690419767559356085918348789404229246728485531858749615433539262424910601549822310460492946111461423395813035613408803644031857106397138788721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6736752219409148939531658228077028464858171000144503726786591835967472505379274560730908298877943433167849 : Int) * (1464502491352244151369 : Int) * (2040690419767559356085918348789404229246728485531858749615433539262424910601549822310460492946111461423395813035613408803644031857106397138788721 : Int) = (9865990408947458738643124807179309575521036531782810350729133860786227753730104497708508839524829708938227481140054338340135281 : Int) * 1811955821736893971563797610410004538094121230958367312544214205648908587485279320965553438993606586280669625656142234601 * 1126236299630863139202121 := rfl
  have hBridge15 : (q11EdgeS004G030082F03LogP5 * (q11EdgeS004G030082F03LogY ^ 2)) = N3.frac (9865990408947458738643124807179309575521036531782810350729133860786227753730104497708508839524829708938227481140054338340135281) (2040690419767559356085918348789404229246728485531858749615433539262424910601549822310460492946111461423395813035613408803644031857106397138788721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2040690419767559356085918348789404229246728485531858749615433539262424910601549822310460492946111461423395813035613408803644031857106397138788721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2040690419767559356085918348789404229246728485531858749615433539262424910601549822310460492946111461423395813035613408803644031857106397138788721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9865990408947458738643124807179309575521036531782810350729133860786227753730104497708508839524829708938227481140054338340135281 : Int) * 2040690419767559356085918348789404229246728485531858749615433539262424910601549822310460492946111461423395813035613408803644031857106397138788721 = (9865990408947458738643124807179309575521036531782810350729133860786227753730104497708508839524829708938227481140054338340135281 : Int) * 2040690419767559356085918348789404229246728485531858749615433539262424910601549822310460492946111461423395813035613408803644031857106397138788721 := rfl
  have hBridge19 : (q11EdgeS004G030082F03LogP5 * (q11EdgeS004G030082F03LogY ^ 2)) = q11EdgeS004G030082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082F03LogY ^ 2) 5 q11EdgeS004G030082F03LogP5 q11EdgeS004G030082F03LogP6 q11EdgeS004G030082F03LogP5_exact hBridge19
def q11EdgeS004G030082F03LogPositive : QI := ⟨((3731284911653 : Rat) / 1099511627776), ((3731284911655 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G030082F03LogPositive_exact : logPos q11EdgeS004G030082F03LogArgument q11EdgeS004G030082F03LogK = q11EdgeS004G030082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G030082F03LogArgument q11EdgeS004G030082F03LogK q11EdgeS004G030082F03LogDown q11EdgeS004G030082F03LogUp q11EdgeS004G030082F03LogY q11EdgeS004G030082F03LogH0 q11EdgeS004G030082F03LogP6 q11EdgeS004G030082F03LogPositive
    q11EdgeS004G030082F03LogDown_exact q11EdgeS004G030082F03LogUp_exact q11EdgeS004G030082F03LogY_exact q11EdgeS004G030082F03LogH0_exact q11EdgeS004G030082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082F03LogDown = N3.frac (511486995101) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G030082F03LogUp = N3.frac (1022973990203) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G030082F03LogY = N3.frac (-38268818787) (1061242808989) := rfl
  have hBridge7 : q11EdgeS004G030082F03LogH0 = N3.frac (697905603752878875817508764633106945614392334558686534779987844107917292153561076488879305589808516287308465800735410890732) (697602991368704179052062080007851747166236673918971415329522469174829806181832538571738074012538535718057805877614760321385) := rfl
  have hBridge8 : q11EdgeS004G030082F03LogP6 = N3.frac (9865990408947458738643124807179309575521036531782810350729133860786227753730104497708508839524829708938227481140054338340135281) (2040690419767559356085918348789404229246728485531858749615433539262424910601549822310460492946111461423395813035613408803644031857106397138788721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (511486995101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 511486995100 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G030082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1061242808989 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061242808988 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-38268818787 : Int) * 1 < (0 : Int) * 1061242808989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38268818786 rfl
  have hBridge16 : q11EdgeS004G030082F03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G030082F03LogY) = N3.frac (38268818787) (1061242808989) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-38268818787) (1061242808989))
  have hInt18 : (1061242808989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (697602991368704179052062080007851747166236673918971415329522469174829806181832538571738074012538535718057805877614760321385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (740326158119252744762193573060342647338168428569757659781899400247087548448410400133472003753027178052040574041037962598674597806929765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-38268818787 : Int) * (697905603752878875817508764633106945614392334558686534779987844107917292153561076488879305589808516287308465800735410890732 : Int) * (740326158119252744762193573060342647338168428569757659781899400247087548448410400133472003753027178052040574041037962598674597806929765 : Int) = (-26708023080450748828220519395528604242508244630348252616232327720228692525408365812889568366330778263828345705699330290711409165782084 : Int) * 1061242808989 * 697602991368704179052062080007851747166236673918971415329522469174829806181832538571738074012538535718057805877614760321385 := rfl
  have hBridge22 : (q11EdgeS004G030082F03LogY * q11EdgeS004G030082F03LogH0) = N3.frac (-26708023080450748828220519395528604242508244630348252616232327720228692525408365812889568366330778263828345705699330290711409165782084) (740326158119252744762193573060342647338168428569757659781899400247087548448410400133472003753027178052040574041037962598674597806929765) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (740326158119252744762193573060342647338168428569757659781899400247087548448410400133472003753027178052040574041037962598674597806929765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (740326158119252744762193573060342647338168428569757659781899400247087548448410400133472003753027178052040574041037962598674597806929765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-26708023080450748828220519395528604242508244630348252616232327720228692525408365812889568366330778263828345705699330290711409165782084 : Int) * (740326158119252744762193573060342647338168428569757659781899400247087548448410400133472003753027178052040574041037962598674597806929765 : Int) = (-53416046160901497656441038791057208485016489260696505232464655440457385050816731625779136732661556527656691411398660581422818331564168 : Int) * 1 * 740326158119252744762193573060342647338168428569757659781899400247087548448410400133472003753027178052040574041037962598674597806929765 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G030082F03LogY * q11EdgeS004G030082F03LogH0)) = N3.frac (-53416046160901497656441038791057208485016489260696505232464655440457385050816731625779136732661556527656691411398660581422818331564168) (740326158119252744762193573060342647338168428569757659781899400247087548448410400133472003753027178052040574041037962598674597806929765) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1061242808989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2040690419767559356085918348789404229246728485531858749615433539262424910601549822310460492946111461423395813035613408803644031857106397138788721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2165668033351066223509408080896963991845594645524431625092259912713897831346475939165586915572240947525652484869095837053452774307280995161009534763030613069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38268818787 : Int) * (9865990408947458738643124807179309575521036531782810350729133860786227753730104497708508839524829708938227481140054338340135281 : Int) * (2165668033351066223509408080896963991845594645524431625092259912713897831346475939165586915572240947525652484869095837053452774307280995161009534763030613069 : Int) = (377559799114290321873293337509369314761388438141203335353641137039893835252807432329380581527763371318390981652732199641271823437654324147 : Int) * 1061242808989 * 2040690419767559356085918348789404229246728485531858749615433539262424910601549822310460492946111461423395813035613408803644031857106397138788721 := rfl
  have hBridge32 : ((-q11EdgeS004G030082F03LogY) * q11EdgeS004G030082F03LogP6) = N3.frac (377559799114290321873293337509369314761388438141203335353641137039893835252807432329380581527763371318390981652732199641271823437654324147) (2165668033351066223509408080896963991845594645524431625092259912713897831346475939165586915572240947525652484869095837053452774307280995161009534763030613069) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1061242808989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1061242808989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1126236299630863139202121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-38268818787 : Int) * (-38268818787 : Int) * (1126236299630863139202121 : Int) = (1464502491352244151369 : Int) * 1061242808989 * 1061242808989 := rfl
  have hBridge37 : (q11EdgeS004G030082F03LogY * q11EdgeS004G030082F03LogY) = N3.frac (1464502491352244151369) (1126236299630863139202121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G030082F03LogY ^ 2) = (q11EdgeS004G030082F03LogY * q11EdgeS004G030082F03LogY) := pow_two q11EdgeS004G030082F03LogY
  have hBridge39 : (q11EdgeS004G030082F03LogY ^ 2) = N3.frac (1464502491352244151369) (1126236299630863139202121) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1126236299630863139202121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1126236299630863139202121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1126236299630863139202121 - (1464502491352244151369 : Int) * 1) * (1126236299630863139202121 : Int) = (1124771797139510895050752 : Int) * 1 * 1126236299630863139202121 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G030082F03LogY ^ 2)) = N3.frac (1124771797139510895050752) (1126236299630863139202121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2165668033351066223509408080896963991845594645524431625092259912713897831346475939165586915572240947525652484869095837053452774307280995161009534763030613069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1126236299630863139202121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2162851904771900298628717670552677640845080805319086280560048835390102692889164911533371763686404276820869578402306476204171826749093580424559602351134998528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1124771797139510895050752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (377559799114290321873293337509369314761388438141203335353641137039893835252807432329380581527763371318390981652732199641271823437654324147 : Int) * 1126236299630863139202121 * (2162851904771900298628717670552677640845080805319086280560048835390102692889164911533371763686404276820869578402306476204171826749093580424559602351134998528 : Int) = (377559799114290321873293337509369314761388438141203335353641137039893835252807432329380581527763371318390981652732199641271823437654324147 : Int) * 2165668033351066223509408080896963991845594645524431625092259912713897831346475939165586915572240947525652484869095837053452774307280995161009534763030613069 * (1124771797139510895050752 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G030082F03LogY) * q11EdgeS004G030082F03LogP6) / ((1 : Rat) - (q11EdgeS004G030082F03LogY ^ 2))) = N3.frac (377559799114290321873293337509369314761388438141203335353641137039893835252807432329380581527763371318390981652732199641271823437654324147) (2162851904771900298628717670552677640845080805319086280560048835390102692889164911533371763686404276820869578402306476204171826749093580424559602351134998528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2162851904771900298628717670552677640845080805319086280560048835390102692889164911533371763686404276820869578402306476204171826749093580424559602351134998528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1081425952385950149314358835276338820422540402659543140280024417695051346444582455766685881843202138410434789201153238102085913374546790212279801175567499264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (377559799114290321873293337509369314761388438141203335353641137039893835252807432329380581527763371318390981652732199641271823437654324147 : Int) * (1081425952385950149314358835276338820422540402659543140280024417695051346444582455766685881843202138410434789201153238102085913374546790212279801175567499264 : Int) = (377559799114290321873293337509369314761388438141203335353641137039893835252807432329380581527763371318390981652732199641271823437654324147 : Int) * 1 * 2162851904771900298628717670552677640845080805319086280560048835390102692889164911533371763686404276820869578402306476204171826749093580424559602351134998528 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G030082F03LogY) * q11EdgeS004G030082F03LogP6) / ((1 : Rat) - (q11EdgeS004G030082F03LogY ^ 2)))) = N3.frac (377559799114290321873293337509369314761388438141203335353641137039893835252807432329380581527763371318390981652732199641271823437654324147) (1081425952385950149314358835276338820422540402659543140280024417695051346444582455766685881843202138410434789201153238102085913374546790212279801175567499264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS004G030082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G030082F03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G030082F03LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G030082F03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1022973990203 : Int) * 549755813888 - (511486995101 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G030082F03LogUp - q11EdgeS004G030082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1022973990202 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (511486995101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1022973990202 : Int) = (1 : Int) * 1099511627776 * (511486995101 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G030082F03LogUp - q11EdgeS004G030082F03LogDown) / q11EdgeS004G030082F03LogDown) = N3.frac (1) (1022973990202) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (740326158119252744762193573060342647338168428569757659781899400247087548448410400133472003753027178052040574041037962598674597806929765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1081425952385950149314358835276338820422540402659543140280024417695051346444582455766685881843202138410434789201153238102085913374546790212279801175567499264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (416348991668590807486028151581390445862678055023924109007809400812594768381164245470174064509632823288017393842443996669303076649200514231727723452593487216640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-53416046160901497656441038791057208485016489260696505232464655440457385050816731625779136732661556527656691411398660581422818331564168 : Int) * 1081425952385950149314358835276338820422540402659543140280024417695051346444582455766685881843202138410434789201153238102085913374546790212279801175567499264 - (377559799114290321873293337509369314761388438141203335353641137039893835252807432329380581527763371318390981652732199641271823437654324147 : Int) * 740326158119252744762193573060342647338168428569757659781899400247087548448410400133472003753027178052040574041037962598674597806929765) * (416348991668590807486028151581390445862678055023924109007809400812594768381164245470174064509632823288017393842443996669303076649200514231727723452593487216640 : Int) = (-30040431118242124679863587131608118202730659417634580989878742619393921938877311129912870104376236811712538502486825124577868403114293683318247375283867123763 : Int) * 740326158119252744762193573060342647338168428569757659781899400247087548448410400133472003753027178052040574041037962598674597806929765 * 1081425952385950149314358835276338820422540402659543140280024417695051346444582455766685881843202138410434789201153238102085913374546790212279801175567499264 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G030082F03LogY * q11EdgeS004G030082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G030082F03LogY) * q11EdgeS004G030082F03LogP6) / ((1 : Rat) - (q11EdgeS004G030082F03LogY ^ 2))))) = N3.frac (-30040431118242124679863587131608118202730659417634580989878742619393921938877311129912870104376236811712538502486825124577868403114293683318247375283867123763) (416348991668590807486028151581390445862678055023924109007809400812594768381164245470174064509632823288017393842443996669303076649200514231727723452593487216640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G030082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (416348991668590807486028151581390445862678055023924109007809400812594768381164245470174064509632823288017393842443996669303076649200514231727723452593487216640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (7941226800319496297569811851146515767339287853697282962948024765254874580024037274745446481888443437347743870591049130807935269340524944910578221370572800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-30040431118242124679863587131608118202730659417634580989878742619393921938877311129912870104376236811712538502486825124577868403114293683318247375283867123763 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 416348991668590807486028151581390445862678055023924109007809400812594768381164245470174064509632823288017393842443996669303076649200514231727723452593487216640) * (7941226800319496297569811851146515767339287853697282962948024765254874580024037274745446481888443437347743870591049130807935269340524944910578221370572800000000000000000000 : Int) = (26949219081917901307317316061120759737942321803269935942404448717380987129759926648170739605675581372440333008328460548203134606035361827630513960942130858706181793769885913 : Int) * 416348991668590807486028151581390445862678055023924109007809400812594768381164245470174064509632823288017393842443996669303076649200514231727723452593487216640 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G030082F03LogY * q11EdgeS004G030082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G030082F03LogY) * q11EdgeS004G030082F03LogP6) / ((1 : Rat) - (q11EdgeS004G030082F03LogY ^ 2))))) + ((q11EdgeS004G030082F03LogK : Rat) * L2.lo)) = N3.frac (26949219081917901307317316061120759737942321803269935942404448717380987129759926648170739605675581372440333008328460548203134606035361827630513960942130858706181793769885913) (7941226800319496297569811851146515767339287853697282962948024765254874580024037274745446481888443437347743870591049130807935269340524944910578221370572800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (740326158119252744762193573060342647338168428569757659781899400247087548448410400133472003753027178052040574041037962598674597806929765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1081425952385950149314358835276338820422540402659543140280024417695051346444582455766685881843202138410434789201153238102085913374546790212279801175567499264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (416348991668590807486028151581390445862678055023924109007809400812594768381164245470174064509632823288017393842443996669303076649200514231727723452593487216640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-53416046160901497656441038791057208485016489260696505232464655440457385050816731625779136732661556527656691411398660581422818331564168 : Int) * 1081425952385950149314358835276338820422540402659543140280024417695051346444582455766685881843202138410434789201153238102085913374546790212279801175567499264 + (377559799114290321873293337509369314761388438141203335353641137039893835252807432329380581527763371318390981652732199641271823437654324147 : Int) * 740326158119252744762193573060342647338168428569757659781899400247087548448410400133472003753027178052040574041037962598674597806929765) * (416348991668590807486028151581390445862678055023924109007809400812594768381164245470174064509632823288017393842443996669303076649200514231727723452593487216640 : Int) = (-30040431118242124389142541813604570360294789535420208623609645250667353716573635609194616959714513918089490726109029209416812530510499959538943328290037530573 : Int) * 740326158119252744762193573060342647338168428569757659781899400247087548448410400133472003753027178052040574041037962598674597806929765 * 1081425952385950149314358835276338820422540402659543140280024417695051346444582455766685881843202138410434789201153238102085913374546790212279801175567499264 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G030082F03LogY * q11EdgeS004G030082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G030082F03LogY) * q11EdgeS004G030082F03LogP6) / ((1 : Rat) - (q11EdgeS004G030082F03LogY ^ 2))))) = N3.frac (-30040431118242124389142541813604570360294789535420208623609645250667353716573635609194616959714513918089490726109029209416812530510499959538943328290037530573) (416348991668590807486028151581390445862678055023924109007809400812594768381164245470174064509632823288017393842443996669303076649200514231727723452593487216640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (416348991668590807486028151581390445862678055023924109007809400812594768381164245470174064509632823288017393842443996669303076649200514231727723452593487216640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1022973990202 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (416348991668590807486028151581390445862678055023924109007809400812594768381164245470174064509632823288017393842443996669303076649200514231727723452593487216640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-30040431118242124389142541813604570360294789535420208623609645250667353716573635609194616959714513918089490726109029209416812530510499959538943328290037530573 : Int) * 1022973990202 + (1 : Int) * 416348991668590807486028151581390445862678055023924109007809400812594768381164245470174064509632823288017393842443996669303076649200514231727723452593487216640) * (416348991668590807486028151581390445862678055023924109007809400812594768381164245470174064509632823288017393842443996669303076649200514231727723452593487216640 : Int) = (-30040431117835125779543115841545452703524798072396657282394052136631033407220258925695770468609293272834983079295245753215682980269760302511523595446009954253 : Int) * 416348991668590807486028151581390445862678055023924109007809400812594768381164245470174064509632823288017393842443996669303076649200514231727723452593487216640 * 1022973990202 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G030082F03LogY * q11EdgeS004G030082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G030082F03LogY) * q11EdgeS004G030082F03LogP6) / ((1 : Rat) - (q11EdgeS004G030082F03LogY ^ 2))))) + ((q11EdgeS004G030082F03LogUp - q11EdgeS004G030082F03LogDown) / q11EdgeS004G030082F03LogDown)) = N3.frac (-30040431117835125779543115841545452703524798072396657282394052136631033407220258925695770468609293272834983079295245753215682980269760302511523595446009954253) (416348991668590807486028151581390445862678055023924109007809400812594768381164245470174064509632823288017393842443996669303076649200514231727723452593487216640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G030082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (416348991668590807486028151581390445862678055023924109007809400812594768381164245470174064509632823288017393842443996669303076649200514231727723452593487216640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (7941226800319496297569811851146515767339287853697282962948024765254874580024037274745446481888443437347743870591049130807935269340524944910578221370572800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-30040431117835125779543115841545452703524798072396657282394052136631033407220258925695770468609293272834983079295245753215682980269760302511523595446009954253 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 416348991668590807486028151581390445862678055023924109007809400812594768381164245470174064509632823288017393842443996669303076649200514231727723452593487216640) * (7941226800319496297569811851146515767339287853697282962948024765254874580024037274745446481888443437347743870591049130807935269340524944910578221370572800000000000000000000 : Int) = (26949219081925664195317846613954424051003768986938928479651116212305198804959360913465388223947843273651660098510569303082175751208563452770765867586644174682680180482207527 : Int) * 416348991668590807486028151581390445862678055023924109007809400812594768381164245470174064509632823288017393842443996669303076649200514231727723452593487216640 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G030082F03LogY * q11EdgeS004G030082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G030082F03LogY) * q11EdgeS004G030082F03LogP6) / ((1 : Rat) - (q11EdgeS004G030082F03LogY ^ 2))))) + ((q11EdgeS004G030082F03LogUp - q11EdgeS004G030082F03LogDown) / q11EdgeS004G030082F03LogDown)) + ((q11EdgeS004G030082F03LogK : Rat) * L2.hi)) = N3.frac (26949219081925664195317846613954424051003768986938928479651116212305198804959360913465388223947843273651660098510569303082175751208563452770765867586644174682680180482207527) (7941226800319496297569811851146515767339287853697282962948024765254874580024037274745446481888443437347743870591049130807935269340524944910578221370572800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (7941226800319496297569811851146515767339287853697282962948024765254874580024037274745446481888443437347743870591049130807935269340524944910578221370572800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3731284911653 : Int) * 7941226800319496297569811851146515767339287853697282962948024765254874580024037274745446481888443437347743870591049130807935269340524944910578221370572800000000000000000000 ≤ (26949219081917901307317316061120759737942321803269935942404448717380987129759926648170739605675581372440333008328460548203134606035361827630513960942130858706181793769885913 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5024339550944590509295774675419252655340457746701333936593781243457679709627392373030507261250522605533601283756650614973778271851187571131980372029766981702795772441919488 rfl
  have hInt115 : (26949219081917901307317316061120759737942321803269935942404448717380987129759926648170739605675581372440333008328460548203134606035361827630513960942130858706181793769885913 : Int) * 1099511627776 < ((3731284911653 : Int)+1) * 7941226800319496297569811851146515767339287853697282962948024765254874580024037274745446481888443437347743870591049130807935269340524944910578221370572800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2916887249374905788274037175727263111998830106995949026354243521797194870396644901714939220637920831814142586834398515834156997489337373778597849340805818297204227558080511 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G030082F03LogY * q11EdgeS004G030082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G030082F03LogY) * q11EdgeS004G030082F03LogP6) / ((1 : Rat) - (q11EdgeS004G030082F03LogY ^ 2))))) + ((q11EdgeS004G030082F03LogK : Rat) * L2.lo))) = N3.frac (3731284911653) 1099511627776 := root129_rdn_cert (3731284911653 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (7941226800319496297569811851146515767339287853697282962948024765254874580024037274745446481888443437347743870591049130807935269340524944910578221370572800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3731284911655 : Int)-1) * 7941226800319496297569811851146515767339287853697282962948024765254874580024037274745446481888443437347743870591049130807935269340524944910578221370572800000000000000000000 < (26949219081925664195317846613954424051003768986938928479651116212305198804959360913465388223947843273651660098510569303082175751208563452770765867586644174682680180482207527 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5618498372331220309489381049225387714145998499083737549193953230316583598033081636769000529616834263481802762480712999631887313917600799617828379286362316405462617609469951 rfl
  have hInt119 : (26949219081925664195317846613954424051003768986938928479651116212305198804959360913465388223947843273651660098510569303082175751208563452770765867586644174682680180482207527 : Int) * 1099511627776 ≤ (3731284911655 : Int) * 7941226800319496297569811851146515767339287853697282962948024765254874580024037274745446481888443437347743870591049130807935269340524944910578221370572800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2322728427988275988080430801921128053193289354613545413754071534938290981990955637976445952271609173865941108110336131176047955422924145292749842084210483594537382390530048 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G030082F03LogY * q11EdgeS004G030082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G030082F03LogY) * q11EdgeS004G030082F03LogP6) / ((1 : Rat) - (q11EdgeS004G030082F03LogY ^ 2))))) + ((q11EdgeS004G030082F03LogUp - q11EdgeS004G030082F03LogDown) / q11EdgeS004G030082F03LogDown)) + ((q11EdgeS004G030082F03LogK : Rat) * L2.hi))) = N3.frac (3731284911655) 1099511627776 := root129_rup_cert (3731284911655 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G030082F03LogPositive.lo = N3.frac (3731284911653) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G030082F03LogPositive.hi = N3.frac (3731284911655) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3731284911653 : Int) * 1099511627776 = (3731284911653 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G030082F03LogY * q11EdgeS004G030082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G030082F03LogY) * q11EdgeS004G030082F03LogP6) / ((1 : Rat) - (q11EdgeS004G030082F03LogY ^ 2))))) + ((q11EdgeS004G030082F03LogK : Rat) * L2.lo))) = q11EdgeS004G030082F03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3731284911655 : Int) * 1099511627776 = (3731284911655 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G030082F03LogY * q11EdgeS004G030082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G030082F03LogY) * q11EdgeS004G030082F03LogP6) / ((1 : Rat) - (q11EdgeS004G030082F03LogY ^ 2))))) + ((q11EdgeS004G030082F03LogUp - q11EdgeS004G030082F03LogDown) / q11EdgeS004G030082F03LogDown)) + ((q11EdgeS004G030082F03LogK : Rat) * L2.hi))) = q11EdgeS004G030082F03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G030082F03LogValue : QI := ⟨((3731284911653 : Rat) / 1099511627776), ((3731284911655 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G030082F03LogValue_exact : logI q11EdgeS004G030082F03LogArgument = q11EdgeS004G030082F03LogValue := by
  refine q11LogI082_exact q11EdgeS004G030082F03LogArgument q11EdgeS004G030082F03LogK q11EdgeS004G030082F03LogPositive q11EdgeS004G030082F03LogValue q11EdgeS004G030082F03LogK_exact q11EdgeS004G030082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082F03LogArgument = N3.frac (1183911093078154851094535210132906170706080201) (39765307621447192390648531926018780025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (39765307621447192390648531926018780025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39765307621447192390648531926018780024999999 rfl
  have hInt7 : (0 : Int) * 39765307621447192390648531926018780025000000 < (1183911093078154851094535210132906170706080201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1183911093078154851094535210132906170706080200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G030082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G030082F03LogPositive.lo = N3.frac (3731284911653) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G030082F03LogPositive.hi = N3.frac (3731284911655) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G030082F03LogValue.lo = N3.frac (3731284911653) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G030082F03LogValue.hi = N3.frac (3731284911655) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3731284911653 : Int) * 1099511627776 = (3731284911653 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G030082F03LogPositive.lo = q11EdgeS004G030082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3731284911655 : Int) * 1099511627776 = (3731284911655 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G030082F03LogPositive.hi = q11EdgeS004G030082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G030082F03AtanMagnitude : Rat := ((33906751581101560621149 : Rat) / 5851776678550000000000)
def q11EdgeS004G030082F03AtanReduced : Rat := ((5851776678550000000000 : Rat) / 33906751581101560621149)
def q11EdgeS004G030082F03AtanRatio : Rat := ((-10499644866901560621149 : Rat) / 141478783002956242484596)
def q11EdgeS004G030082F03AtanDown : Rat := ((-40799338861 : Rat) / 549755813888)
def q11EdgeS004G030082F03AtanUp : Rat := ((-81598677721 : Rat) / 1099511627776)
def q11EdgeS004G030082F03AtanIndex : Nat := 1
theorem q11EdgeS004G030082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G030082F03AtanArgument = q11EdgeS004G030082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G030082F03AtanArgument = N3.frac (33906751581101560621149) (5851776678550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5851776678550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5851776678549999999999 rfl
  have hInt5 : (0 : Int) * 5851776678550000000000 ≤ (33906751581101560621149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33906751581101560621149 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G030082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G030082F03AtanMagnitude = N3.frac (33906751581101560621149) (5851776678550000000000) := rfl
  have hInt8 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (33906751581101560621149 : Int) * 5851776678550000000000 = (33906751581101560621149 : Int) * 5851776678550000000000 := rfl
  have hBridge11 : q11EdgeS004G030082F03AtanArgument = q11EdgeS004G030082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G030082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G030082F03AtanMagnitude = q11EdgeS004G030082F03AtanReduced := by
  have hBridge1 : q11EdgeS004G030082F03AtanMagnitude = N3.frac (33906751581101560621149) (5851776678550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5851776678550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5851776678549999999999 rfl
  have hInt5 : (1 : Int) * 5851776678550000000000 < (33906751581101560621149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28054974902551560621148 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G030082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (33906751581101560621149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (33906751581101560621149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5851776678550000000000 * (33906751581101560621149 : Int) = (5851776678550000000000 : Int) * 1 * (33906751581101560621149 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G030082F03AtanMagnitude) = N3.frac (5851776678550000000000) (33906751581101560621149) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G030082F03AtanReduced = N3.frac (5851776678550000000000) (33906751581101560621149) := rfl
  have hInt14 : (33906751581101560621149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (33906751581101560621149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5851776678550000000000 : Int) * 33906751581101560621149 = (5851776678550000000000 : Int) * 33906751581101560621149 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G030082F03AtanMagnitude) = q11EdgeS004G030082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G030082F03AtanIndex_exact : atIdx q11EdgeS004G030082F03AtanReduced = q11EdgeS004G030082F03AtanIndex := by
  have hBridge1 : q11EdgeS004G030082F03AtanReduced = N3.frac (5851776678550000000000) (33906751581101560621149) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (33906751581101560621149 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33906751581101560621148 rfl
  have hInt12 : (1 : Int) * 33906751581101560621149 ≤ (5851776678550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12907461847298439378851 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G030082F03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (33906751581101560621149 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33906751581101560621148 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (5851776678550000000000 : Int) * 8 < (3 : Int) * 33906751581101560621149 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54906041314904681863446 rfl
  have hBridge25 : q11EdgeS004G030082F03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G030082F03AtanIndex]
theorem q11EdgeS004G030082F03AtanRatio_exact : (q11EdgeS004G030082F03AtanReduced - (q11EdgeS004G030082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G030082F03AtanReduced * ((q11EdgeS004G030082F03AtanIndex : Rat) / 4)) = q11EdgeS004G030082F03AtanRatio := by
  have hBridge1 : q11EdgeS004G030082F03AtanReduced = N3.frac (5851776678550000000000) (33906751581101560621149) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G030082F03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G030082F03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G030082F03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G030082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (33906751581101560621149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (135627006324406242484596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5851776678550000000000 : Int) * 4 - (1 : Int) * 33906751581101560621149) * (135627006324406242484596 : Int) = (-10499644866901560621149 : Int) * 33906751581101560621149 * 4 := rfl
  have hBridge16 : (q11EdgeS004G030082F03AtanReduced - ((q11EdgeS004G030082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-10499644866901560621149) (135627006324406242484596) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (33906751581101560621149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33906751581101560621149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5851776678550000000000 : Int) * (1 : Int) * (33906751581101560621149 : Int) = (1462944169637500000000 : Int) * 33906751581101560621149 * 4 := rfl
  have hBridge22 : (q11EdgeS004G030082F03AtanReduced * ((q11EdgeS004G030082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (1462944169637500000000) (33906751581101560621149) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (33906751581101560621149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33906751581101560621149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 33906751581101560621149 + (1462944169637500000000 : Int) * 1) * (33906751581101560621149 : Int) = (35369695750739060621149 : Int) * 1 * 33906751581101560621149 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G030082F03AtanReduced * ((q11EdgeS004G030082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (35369695750739060621149) (33906751581101560621149) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (135627006324406242484596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (33906751581101560621149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (141478783002956242484596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35369695750739060621149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-10499644866901560621149 : Int) * 33906751581101560621149 * (141478783002956242484596 : Int) = (-10499644866901560621149 : Int) * 135627006324406242484596 * (35369695750739060621149 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G030082F03AtanReduced - ((q11EdgeS004G030082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G030082F03AtanReduced * ((q11EdgeS004G030082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-10499644866901560621149) (141478783002956242484596) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G030082F03AtanRatio = N3.frac (-10499644866901560621149) (141478783002956242484596) := rfl
  have hInt35 : (141478783002956242484596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (141478783002956242484596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-10499644866901560621149 : Int) * 141478783002956242484596 = (-10499644866901560621149 : Int) * 141478783002956242484596 := rfl
  have hBridge38 : ((q11EdgeS004G030082F03AtanReduced - ((q11EdgeS004G030082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G030082F03AtanReduced * ((q11EdgeS004G030082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G030082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G030082F03AtanDown_exact : rdn q11EdgeS004G030082F03AtanRatio = q11EdgeS004G030082F03AtanDown := by
  have hBridge1 : q11EdgeS004G030082F03AtanRatio = N3.frac (-10499644866901560621149) (141478783002956242484596) := rfl
  have hInt2 : 0 < (141478783002956242484596 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-81598677722 : Int) * 141478783002956242484596 ≤ (-10499644866901560621149 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82140019654354911935688 rfl
  have hInt4 : (-10499644866901560621149 : Int) * 1099511627776 < ((-81598677722 : Int)+1) * 141478783002956242484596 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59338763348601330548907 rfl
  have hBridge5 : (rdn q11EdgeS004G030082F03AtanRatio) = N3.frac (-81598677722) 1099511627776 := root129_rdn_cert (-81598677722 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G030082F03AtanDown = N3.frac (-40799338861) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-81598677722 : Int) * 549755813888 = (-40799338861 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G030082F03AtanRatio) = q11EdgeS004G030082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G030082F03AtanUp_exact : rup q11EdgeS004G030082F03AtanRatio = q11EdgeS004G030082F03AtanUp := by
  have hBridge1 : q11EdgeS004G030082F03AtanRatio = N3.frac (-10499644866901560621149) (141478783002956242484596) := rfl
  have hInt2 : 0 < (141478783002956242484596 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-81598677721 : Int)-1) * 141478783002956242484596 < (-10499644866901560621149 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82140019654354911935687 rfl
  have hInt4 : (-10499644866901560621149 : Int) * 1099511627776 ≤ (-81598677721 : Int) * 141478783002956242484596 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59338763348601330548908 rfl
  have hBridge5 : (rup q11EdgeS004G030082F03AtanRatio) = N3.frac (-81598677721) 1099511627776 := root129_rup_cert (-81598677721 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G030082F03AtanUp = N3.frac (-81598677721) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-81598677721 : Int) * 1099511627776 = (-81598677721 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G030082F03AtanRatio) = q11EdgeS004G030082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G030082F03AtanH0 : Rat := ((8721800126865043581603791877871904151666086898687268190240538399002445456712369321399923034664642062207624065169101466477 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G030082F03AtanH1 : Rat := ((9605251247323088875138500458710356876549314828842989604264833481315800702673691566702697367975323 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G030082F03AtanH2 : Rat := ((19056697230954521261364820798273308546608203445450563678523316936504169117 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G030082F03AtanH3 : Rat := ((9004477993988520573008547063104508088522520529199 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G030082F03AtanH4 : Rat := ((3309564729476777887446095 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G030082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G030082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G030082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G030082F03AtanP1 : Rat := ((1664586051494704777321 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G030082F03AtanP2 : Rat := ((2770846722830731944627928315446220195937041 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G030082F03AtanP3 : Rat := ((4612312805653850740156353712362306558321658329597257856840647161 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G030082F03AtanP4 : Rat := ((7677591561421807055956076928835581751165556977444009759781952465693921261364035835681 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G030082F03AtanP5 : Rat := ((12780011822216190976312625878192806679296691170330868376372275543897438863214617494485123474539433251390601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G030082F03AtanP6 : Rat := ((21273429417198496308191276649678918257649057110773099620336946975525922297074185953909304688572448193729590916769381281297359921 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G030082F03AtanH6_exact : hsum (-q11EdgeS004G030082F03AtanDown ^ 2) 6 0 = q11EdgeS004G030082F03AtanH6 := by
  have hBridge1 : q11EdgeS004G030082F03AtanDown = N3.frac (-40799338861) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-40799338861 : Int) * (-40799338861 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1664586051494704777321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G030082F03AtanDown * q11EdgeS004G030082F03AtanDown) = N3.frac (1664586051494704777321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F03AtanDown ^ 2) = (q11EdgeS004G030082F03AtanDown * q11EdgeS004G030082F03AtanDown) := pow_two q11EdgeS004G030082F03AtanDown
  have hBridge8 : (q11EdgeS004G030082F03AtanDown ^ 2) = N3.frac (1664586051494704777321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082F03AtanDown ^ 2)) = N3.frac (-1664586051494704777321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1664586051494704777321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G030082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G030082F03AtanH5_exact : hsum (-q11EdgeS004G030082F03AtanDown ^ 2) 5 1 = q11EdgeS004G030082F03AtanH5 := by
  have hBridge1 : q11EdgeS004G030082F03AtanDown = N3.frac (-40799338861) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-40799338861 : Int) * (-40799338861 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1664586051494704777321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G030082F03AtanDown * q11EdgeS004G030082F03AtanDown) = N3.frac (1664586051494704777321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F03AtanDown ^ 2) = (q11EdgeS004G030082F03AtanDown * q11EdgeS004G030082F03AtanDown) := pow_two q11EdgeS004G030082F03AtanDown
  have hBridge8 : (q11EdgeS004G030082F03AtanDown ^ 2) = N3.frac (1664586051494704777321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082F03AtanDown ^ 2)) = N3.frac (-1664586051494704777321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1664586051494704777321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1664586051494704777321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G030082F03AtanDown ^ 2)) * q11EdgeS004G030082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G030082F03AtanDown ^ 2)) * q11EdgeS004G030082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G030082F03AtanDown ^ 2)) * q11EdgeS004G030082F03AtanH6)) = q11EdgeS004G030082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082F03AtanDown ^ 2) 5 0 q11EdgeS004G030082F03AtanH6 q11EdgeS004G030082F03AtanH5 q11EdgeS004G030082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0060ef586f403a16 : q11EdgeS004G030082F03AtanH4 = N3.frac (3309564729476777887446095) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G030082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F03AtanH4_exact : hsum (-q11EdgeS004G030082F03AtanDown ^ 2) 4 2 = q11EdgeS004G030082F03AtanH4 := by
  have hBridge1 : q11EdgeS004G030082F03AtanDown = N3.frac (-40799338861) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-40799338861 : Int) * (-40799338861 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1664586051494704777321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G030082F03AtanDown * q11EdgeS004G030082F03AtanDown) = N3.frac (1664586051494704777321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F03AtanDown ^ 2) = (q11EdgeS004G030082F03AtanDown * q11EdgeS004G030082F03AtanDown) := pow_two q11EdgeS004G030082F03AtanDown
  have hBridge8 : (q11EdgeS004G030082F03AtanDown ^ 2) = N3.frac (1664586051494704777321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082F03AtanDown ^ 2)) = N3.frac (-1664586051494704777321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1664586051494704777321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082F03AtanH4 = N3.frac (3309564729476777887446095) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0060ef586f403a16
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1664586051494704777321 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1664586051494704777321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G030082F03AtanDown ^ 2)) * q11EdgeS004G030082F03AtanH5) = N3.frac (-1664586051494704777321) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1664586051494704777321 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3309564729476777887446095 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G030082F03AtanDown ^ 2)) * q11EdgeS004G030082F03AtanH5)) = N3.frac (3309564729476777887446095) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3309564729476777887446095 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3309564729476777887446095 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G030082F03AtanDown ^ 2)) * q11EdgeS004G030082F03AtanH5)) = q11EdgeS004G030082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082F03AtanDown ^ 2) 4 1 q11EdgeS004G030082F03AtanH5 q11EdgeS004G030082F03AtanH4 q11EdgeS004G030082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e2c9dee75d18f50d : q11EdgeS004G030082F03AtanH3 = N3.frac (9004477993988520573008547063104508088522520529199) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G030082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F03AtanH3_exact : hsum (-q11EdgeS004G030082F03AtanDown ^ 2) 3 3 = q11EdgeS004G030082F03AtanH3 := by
  have hBridge1 : q11EdgeS004G030082F03AtanDown = N3.frac (-40799338861) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-40799338861 : Int) * (-40799338861 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1664586051494704777321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G030082F03AtanDown * q11EdgeS004G030082F03AtanDown) = N3.frac (1664586051494704777321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F03AtanDown ^ 2) = (q11EdgeS004G030082F03AtanDown * q11EdgeS004G030082F03AtanDown) := pow_two q11EdgeS004G030082F03AtanDown
  have hBridge8 : (q11EdgeS004G030082F03AtanDown ^ 2) = N3.frac (1664586051494704777321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082F03AtanDown ^ 2)) = N3.frac (-1664586051494704777321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1664586051494704777321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082F03AtanH3 = N3.frac (9004477993988520573008547063104508088522520529199) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e2c9dee75d18f50d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082F03AtanH4 = N3.frac (3309564729476777887446095) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0060ef586f403a16
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1664586051494704777321 : Int) * (3309564729476777887446095 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-5509055285205890482393262761070442228366011495 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082F03AtanDown ^ 2)) * q11EdgeS004G030082F03AtanH4) = N3.frac (-5509055285205890482393262761070442228366011495) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-5509055285205890482393262761070442228366011495 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9004477993988520573008547063104508088522520529199 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G030082F03AtanDown ^ 2)) * q11EdgeS004G030082F03AtanH4)) = N3.frac (9004477993988520573008547063104508088522520529199) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9004477993988520573008547063104508088522520529199 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9004477993988520573008547063104508088522520529199 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G030082F03AtanDown ^ 2)) * q11EdgeS004G030082F03AtanH4)) = q11EdgeS004G030082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082F03AtanDown ^ 2) 3 2 q11EdgeS004G030082F03AtanH4 q11EdgeS004G030082F03AtanH3 q11EdgeS004G030082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ab629147042b5088 : q11EdgeS004G030082F03AtanH2 = N3.frac (19056697230954521261364820798273308546608203445450563678523316936504169117) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G030082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F03AtanH2_exact : hsum (-q11EdgeS004G030082F03AtanDown ^ 2) 2 4 = q11EdgeS004G030082F03AtanH2 := by
  have hBridge1 : q11EdgeS004G030082F03AtanDown = N3.frac (-40799338861) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-40799338861 : Int) * (-40799338861 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1664586051494704777321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G030082F03AtanDown * q11EdgeS004G030082F03AtanDown) = N3.frac (1664586051494704777321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F03AtanDown ^ 2) = (q11EdgeS004G030082F03AtanDown * q11EdgeS004G030082F03AtanDown) := pow_two q11EdgeS004G030082F03AtanDown
  have hBridge8 : (q11EdgeS004G030082F03AtanDown ^ 2) = N3.frac (1664586051494704777321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082F03AtanDown ^ 2)) = N3.frac (-1664586051494704777321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1664586051494704777321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082F03AtanH2 = N3.frac (19056697230954521261364820798273308546608203445450563678523316936504169117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ab629147042b5088
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082F03AtanH3 = N3.frac (9004477993988520573008547063104508088522520529199) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e2c9dee75d18f50d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1664586051494704777321 : Int) * (9004477993988520573008547063104508088522520529199 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-14988728469784311480864490391721201517254125081149570477440042373495879 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082F03AtanDown ^ 2)) * q11EdgeS004G030082F03AtanH3) = N3.frac (-14988728469784311480864490391721201517254125081149570477440042373495879) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-14988728469784311480864490391721201517254125081149570477440042373495879 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19056697230954521261364820798273308546608203445450563678523316936504169117 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G030082F03AtanDown ^ 2)) * q11EdgeS004G030082F03AtanH3)) = N3.frac (19056697230954521261364820798273308546608203445450563678523316936504169117) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19056697230954521261364820798273308546608203445450563678523316936504169117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19056697230954521261364820798273308546608203445450563678523316936504169117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G030082F03AtanDown ^ 2)) * q11EdgeS004G030082F03AtanH3)) = q11EdgeS004G030082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082F03AtanDown ^ 2) 2 3 q11EdgeS004G030082F03AtanH3 q11EdgeS004G030082F03AtanH2 q11EdgeS004G030082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4d2b0324235b7d89 : q11EdgeS004G030082F03AtanH1 = N3.frac (9605251247323088875138500458710356876549314828842989604264833481315800702673691566702697367975323) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G030082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F03AtanH1_exact : hsum (-q11EdgeS004G030082F03AtanDown ^ 2) 1 5 = q11EdgeS004G030082F03AtanH1 := by
  have hBridge1 : q11EdgeS004G030082F03AtanDown = N3.frac (-40799338861) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-40799338861 : Int) * (-40799338861 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1664586051494704777321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G030082F03AtanDown * q11EdgeS004G030082F03AtanDown) = N3.frac (1664586051494704777321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F03AtanDown ^ 2) = (q11EdgeS004G030082F03AtanDown * q11EdgeS004G030082F03AtanDown) := pow_two q11EdgeS004G030082F03AtanDown
  have hBridge8 : (q11EdgeS004G030082F03AtanDown ^ 2) = N3.frac (1664586051494704777321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082F03AtanDown ^ 2)) = N3.frac (-1664586051494704777321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1664586051494704777321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082F03AtanH1 = N3.frac (9605251247323088875138500458710356876549314828842989604264833481315800702673691566702697367975323) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4d2b0324235b7d89
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082F03AtanH2 = N3.frac (19056697230954521261364820798273308546608203445450563678523316936504169117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ab629147042b5088
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1664586051494704777321 : Int) * (19056697230954521261364820798273308546608203445450563678523316936504169117 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-31721512398204660667163879671802078005855965383314885144670647725854700750682789846213610195557 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082F03AtanDown ^ 2)) * q11EdgeS004G030082F03AtanH2) = N3.frac (-31721512398204660667163879671802078005855965383314885144670647725854700750682789846213610195557) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-31721512398204660667163879671802078005855965383314885144670647725854700750682789846213610195557 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9605251247323088875138500458710356876549314828842989604264833481315800702673691566702697367975323 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G030082F03AtanDown ^ 2)) * q11EdgeS004G030082F03AtanH2)) = N3.frac (9605251247323088875138500458710356876549314828842989604264833481315800702673691566702697367975323) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9605251247323088875138500458710356876549314828842989604264833481315800702673691566702697367975323 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9605251247323088875138500458710356876549314828842989604264833481315800702673691566702697367975323 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G030082F03AtanDown ^ 2)) * q11EdgeS004G030082F03AtanH2)) = q11EdgeS004G030082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082F03AtanDown ^ 2) 1 4 q11EdgeS004G030082F03AtanH2 q11EdgeS004G030082F03AtanH1 q11EdgeS004G030082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0a1ee193b82b9be4 : q11EdgeS004G030082F03AtanH0 = N3.frac (8721800126865043581603791877871904151666086898687268190240538399002445456712369321399923034664642062207624065169101466477) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G030082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F03AtanH0_exact : hsum (-q11EdgeS004G030082F03AtanDown ^ 2) 0 6 = q11EdgeS004G030082F03AtanH0 := by
  have hBridge1 : q11EdgeS004G030082F03AtanDown = N3.frac (-40799338861) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-40799338861 : Int) * (-40799338861 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1664586051494704777321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G030082F03AtanDown * q11EdgeS004G030082F03AtanDown) = N3.frac (1664586051494704777321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F03AtanDown ^ 2) = (q11EdgeS004G030082F03AtanDown * q11EdgeS004G030082F03AtanDown) := pow_two q11EdgeS004G030082F03AtanDown
  have hBridge8 : (q11EdgeS004G030082F03AtanDown ^ 2) = N3.frac (1664586051494704777321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082F03AtanDown ^ 2)) = N3.frac (-1664586051494704777321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1664586051494704777321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082F03AtanH0 = N3.frac (8721800126865043581603791877871904151666086898687268190240538399002445456712369321399923034664642062207624065169101466477) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0a1ee193b82b9be4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082F03AtanH1 = N3.frac (9605251247323088875138500458710356876549314828842989604264833481315800702673691566702697367975323) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4d2b0324235b7d89
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1664586051494704777321 : Int) * (9605251247323088875138500458710356876549314828842989604264833481315800702673691566702697367975323 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-15988767247396128511208054735943645748396081931149262843675146323085803334852103787304650018636830297653757961338049683 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082F03AtanDown ^ 2)) * q11EdgeS004G030082F03AtanH1) = N3.frac (-15988767247396128511208054735943645748396081931149262843675146323085803334852103787304650018636830297653757961338049683) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-15988767247396128511208054735943645748396081931149262843675146323085803334852103787304650018636830297653757961338049683 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8721800126865043581603791877871904151666086898687268190240538399002445456712369321399923034664642062207624065169101466477 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G030082F03AtanDown ^ 2)) * q11EdgeS004G030082F03AtanH1)) = N3.frac (8721800126865043581603791877871904151666086898687268190240538399002445456712369321399923034664642062207624065169101466477) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8721800126865043581603791877871904151666086898687268190240538399002445456712369321399923034664642062207624065169101466477 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8721800126865043581603791877871904151666086898687268190240538399002445456712369321399923034664642062207624065169101466477 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G030082F03AtanDown ^ 2)) * q11EdgeS004G030082F03AtanH1)) = q11EdgeS004G030082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082F03AtanDown ^ 2) 0 5 q11EdgeS004G030082F03AtanH1 q11EdgeS004G030082F03AtanH0 q11EdgeS004G030082F03AtanH1_exact hBridge33
theorem q11EdgeS004G030082F03AtanP0_exact : (q11EdgeS004G030082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G030082F03AtanP0 := by
  have hBridge1 : q11EdgeS004G030082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G030082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8d064376bd7a86c3 : q11EdgeS004G030082F03AtanP1 = N3.frac (1664586051494704777321) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G030082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F03AtanP1_exact : (q11EdgeS004G030082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G030082F03AtanP1 := by
  have hBridge1 : q11EdgeS004G030082F03AtanP1 = N3.frac (1664586051494704777321) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8d064376bd7a86c3
  have hBridge2 : q11EdgeS004G030082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G030082F03AtanDown = N3.frac (-40799338861) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-40799338861 : Int) * (-40799338861 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1664586051494704777321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G030082F03AtanDown * q11EdgeS004G030082F03AtanDown) = N3.frac (1664586051494704777321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082F03AtanDown ^ 2) = (q11EdgeS004G030082F03AtanDown * q11EdgeS004G030082F03AtanDown) := pow_two q11EdgeS004G030082F03AtanDown
  have hBridge10 : (q11EdgeS004G030082F03AtanDown ^ 2) = N3.frac (1664586051494704777321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1664586051494704777321 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1664586051494704777321 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082F03AtanP0 * (q11EdgeS004G030082F03AtanDown ^ 2)) = N3.frac (1664586051494704777321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1664586051494704777321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1664586051494704777321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082F03AtanP0 * (q11EdgeS004G030082F03AtanDown ^ 2)) = q11EdgeS004G030082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082F03AtanDown ^ 2) 0 q11EdgeS004G030082F03AtanP0 q11EdgeS004G030082F03AtanP1 q11EdgeS004G030082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6f1f87aefba81027 : q11EdgeS004G030082F03AtanP2 = N3.frac (2770846722830731944627928315446220195937041) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G030082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F03AtanP2_exact : (q11EdgeS004G030082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G030082F03AtanP2 := by
  have hBridge1 : q11EdgeS004G030082F03AtanP2 = N3.frac (2770846722830731944627928315446220195937041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6f1f87aefba81027
  have hBridge2 : q11EdgeS004G030082F03AtanP1 = N3.frac (1664586051494704777321) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8d064376bd7a86c3
  have hBridge3 : q11EdgeS004G030082F03AtanDown = N3.frac (-40799338861) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-40799338861 : Int) * (-40799338861 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1664586051494704777321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G030082F03AtanDown * q11EdgeS004G030082F03AtanDown) = N3.frac (1664586051494704777321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082F03AtanDown ^ 2) = (q11EdgeS004G030082F03AtanDown * q11EdgeS004G030082F03AtanDown) := pow_two q11EdgeS004G030082F03AtanDown
  have hBridge10 : (q11EdgeS004G030082F03AtanDown ^ 2) = N3.frac (1664586051494704777321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1664586051494704777321 : Int) * (1664586051494704777321 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2770846722830731944627928315446220195937041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082F03AtanP1 * (q11EdgeS004G030082F03AtanDown ^ 2)) = N3.frac (2770846722830731944627928315446220195937041) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2770846722830731944627928315446220195937041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2770846722830731944627928315446220195937041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082F03AtanP1 * (q11EdgeS004G030082F03AtanDown ^ 2)) = q11EdgeS004G030082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082F03AtanDown ^ 2) 1 q11EdgeS004G030082F03AtanP1 q11EdgeS004G030082F03AtanP2 q11EdgeS004G030082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_30de0cafda1170e3 : q11EdgeS004G030082F03AtanP3 = N3.frac (4612312805653850740156353712362306558321658329597257856840647161) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G030082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F03AtanP3_exact : (q11EdgeS004G030082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G030082F03AtanP3 := by
  have hBridge1 : q11EdgeS004G030082F03AtanP3 = N3.frac (4612312805653850740156353712362306558321658329597257856840647161) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_30de0cafda1170e3
  have hBridge2 : q11EdgeS004G030082F03AtanP2 = N3.frac (2770846722830731944627928315446220195937041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6f1f87aefba81027
  have hBridge3 : q11EdgeS004G030082F03AtanDown = N3.frac (-40799338861) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-40799338861 : Int) * (-40799338861 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1664586051494704777321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G030082F03AtanDown * q11EdgeS004G030082F03AtanDown) = N3.frac (1664586051494704777321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082F03AtanDown ^ 2) = (q11EdgeS004G030082F03AtanDown * q11EdgeS004G030082F03AtanDown) := pow_two q11EdgeS004G030082F03AtanDown
  have hBridge10 : (q11EdgeS004G030082F03AtanDown ^ 2) = N3.frac (1664586051494704777321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2770846722830731944627928315446220195937041 : Int) * (1664586051494704777321 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (4612312805653850740156353712362306558321658329597257856840647161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082F03AtanP2 * (q11EdgeS004G030082F03AtanDown ^ 2)) = N3.frac (4612312805653850740156353712362306558321658329597257856840647161) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4612312805653850740156353712362306558321658329597257856840647161 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (4612312805653850740156353712362306558321658329597257856840647161 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082F03AtanP2 * (q11EdgeS004G030082F03AtanDown ^ 2)) = q11EdgeS004G030082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082F03AtanDown ^ 2) 2 q11EdgeS004G030082F03AtanP2 q11EdgeS004G030082F03AtanP3 q11EdgeS004G030082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8836aa36ab5e965e : q11EdgeS004G030082F03AtanP4 = N3.frac (7677591561421807055956076928835581751165556977444009759781952465693921261364035835681) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G030082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F03AtanP4_exact : (q11EdgeS004G030082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G030082F03AtanP4 := by
  have hBridge1 : q11EdgeS004G030082F03AtanP4 = N3.frac (7677591561421807055956076928835581751165556977444009759781952465693921261364035835681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8836aa36ab5e965e
  have hBridge2 : q11EdgeS004G030082F03AtanP3 = N3.frac (4612312805653850740156353712362306558321658329597257856840647161) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_30de0cafda1170e3
  have hBridge3 : q11EdgeS004G030082F03AtanDown = N3.frac (-40799338861) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-40799338861 : Int) * (-40799338861 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1664586051494704777321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G030082F03AtanDown * q11EdgeS004G030082F03AtanDown) = N3.frac (1664586051494704777321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082F03AtanDown ^ 2) = (q11EdgeS004G030082F03AtanDown * q11EdgeS004G030082F03AtanDown) := pow_two q11EdgeS004G030082F03AtanDown
  have hBridge10 : (q11EdgeS004G030082F03AtanDown ^ 2) = N3.frac (1664586051494704777321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4612312805653850740156353712362306558321658329597257856840647161 : Int) * (1664586051494704777321 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (7677591561421807055956076928835581751165556977444009759781952465693921261364035835681 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082F03AtanP3 * (q11EdgeS004G030082F03AtanDown ^ 2)) = N3.frac (7677591561421807055956076928835581751165556977444009759781952465693921261364035835681) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7677591561421807055956076928835581751165556977444009759781952465693921261364035835681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (7677591561421807055956076928835581751165556977444009759781952465693921261364035835681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082F03AtanP3 * (q11EdgeS004G030082F03AtanDown ^ 2)) = q11EdgeS004G030082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082F03AtanDown ^ 2) 3 q11EdgeS004G030082F03AtanP3 q11EdgeS004G030082F03AtanP4 q11EdgeS004G030082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7a404548ed749b6d : q11EdgeS004G030082F03AtanP5 = N3.frac (12780011822216190976312625878192806679296691170330868376372275543897438863214617494485123474539433251390601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G030082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F03AtanP5_exact : (q11EdgeS004G030082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G030082F03AtanP5 := by
  have hBridge1 : q11EdgeS004G030082F03AtanP5 = N3.frac (12780011822216190976312625878192806679296691170330868376372275543897438863214617494485123474539433251390601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7a404548ed749b6d
  have hBridge2 : q11EdgeS004G030082F03AtanP4 = N3.frac (7677591561421807055956076928835581751165556977444009759781952465693921261364035835681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8836aa36ab5e965e
  have hBridge3 : q11EdgeS004G030082F03AtanDown = N3.frac (-40799338861) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-40799338861 : Int) * (-40799338861 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1664586051494704777321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G030082F03AtanDown * q11EdgeS004G030082F03AtanDown) = N3.frac (1664586051494704777321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082F03AtanDown ^ 2) = (q11EdgeS004G030082F03AtanDown * q11EdgeS004G030082F03AtanDown) := pow_two q11EdgeS004G030082F03AtanDown
  have hBridge10 : (q11EdgeS004G030082F03AtanDown ^ 2) = N3.frac (1664586051494704777321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7677591561421807055956076928835581751165556977444009759781952465693921261364035835681 : Int) * (1664586051494704777321 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (12780011822216190976312625878192806679296691170330868376372275543897438863214617494485123474539433251390601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082F03AtanP4 * (q11EdgeS004G030082F03AtanDown ^ 2)) = N3.frac (12780011822216190976312625878192806679296691170330868376372275543897438863214617494485123474539433251390601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12780011822216190976312625878192806679296691170330868376372275543897438863214617494485123474539433251390601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (12780011822216190976312625878192806679296691170330868376372275543897438863214617494485123474539433251390601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082F03AtanP4 * (q11EdgeS004G030082F03AtanDown ^ 2)) = q11EdgeS004G030082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082F03AtanDown ^ 2) 4 q11EdgeS004G030082F03AtanP4 q11EdgeS004G030082F03AtanP5 q11EdgeS004G030082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d0e5ea4b51d89769 : q11EdgeS004G030082F03AtanP6 = N3.frac (21273429417198496308191276649678918257649057110773099620336946975525922297074185953909304688572448193729590916769381281297359921) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G030082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F03AtanP6_exact : (q11EdgeS004G030082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G030082F03AtanP6 := by
  have hBridge1 : q11EdgeS004G030082F03AtanP6 = N3.frac (21273429417198496308191276649678918257649057110773099620336946975525922297074185953909304688572448193729590916769381281297359921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d0e5ea4b51d89769
  have hBridge2 : q11EdgeS004G030082F03AtanP5 = N3.frac (12780011822216190976312625878192806679296691170330868376372275543897438863214617494485123474539433251390601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7a404548ed749b6d
  have hBridge3 : q11EdgeS004G030082F03AtanDown = N3.frac (-40799338861) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-40799338861 : Int) * (-40799338861 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1664586051494704777321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G030082F03AtanDown * q11EdgeS004G030082F03AtanDown) = N3.frac (1664586051494704777321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082F03AtanDown ^ 2) = (q11EdgeS004G030082F03AtanDown * q11EdgeS004G030082F03AtanDown) := pow_two q11EdgeS004G030082F03AtanDown
  have hBridge10 : (q11EdgeS004G030082F03AtanDown ^ 2) = N3.frac (1664586051494704777321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12780011822216190976312625878192806679296691170330868376372275543897438863214617494485123474539433251390601 : Int) * (1664586051494704777321 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (21273429417198496308191276649678918257649057110773099620336946975525922297074185953909304688572448193729590916769381281297359921 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082F03AtanP5 * (q11EdgeS004G030082F03AtanDown ^ 2)) = N3.frac (21273429417198496308191276649678918257649057110773099620336946975525922297074185953909304688572448193729590916769381281297359921) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21273429417198496308191276649678918257649057110773099620336946975525922297074185953909304688572448193729590916769381281297359921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (21273429417198496308191276649678918257649057110773099620336946975525922297074185953909304688572448193729590916769381281297359921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082F03AtanP5 * (q11EdgeS004G030082F03AtanDown ^ 2)) = q11EdgeS004G030082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082F03AtanDown ^ 2) 5 q11EdgeS004G030082F03AtanP5 q11EdgeS004G030082F03AtanP6 q11EdgeS004G030082F03AtanP5_exact hBridge19
def q11EdgeS004G030082F03AtanSeries : QI := ⟨((-1398112986117615082034417620689297071589899826512181761834934954286800112799731359537794694231274102476775882527020553237810142755914226363978316785036513349 : Rat) / (45045 * 2 ^ 507)), ((-1398112986100443641971652773882256251943758682960377057988363527872793529480862540172147942644901478515826165233756116965492965158164528302474224104993763259 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G030082F03AtanShifted : QI := ⟨((307608847168959129924113352459492037270842406124082580930454519311212003505980037282973381738845573856821052489184383824643710865942814969066774030128480751354616853689547 : Rat) / (4295825958251953125 * 2 ^ 507)), ((307608847170596726064070019031090790011991892742560030349699350253441570633216516416834416168614046212098804795962571250122242742840659242781631289711644815542841549130549 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G030082F03AtanPositive : QI := ⟨((2519707190239131903083020877925134607562401761301864598298711578295461890570970697036364552056469858998677174940103480313626440784958668809843340875646624733222407441609931 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2519707190240769499231977170957468327987556626942168170997472927851217449729596022585990378164647057264887355305281347472922214525047793808571027195356095409354429959637813 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G030082F03AtanValue : QI := ⟨((1539201302601 : Rat) / 1099511627776), ((1539201302603 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_0e2e09597e952986 : q11EdgeS004G030082F03AtanSeries.lo = N3.frac (-1398112986117615082034417620689297071589899826512181761834934954286800112799731359537794694231274102476775882527020553237810142755914226363978316785036513349) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G030082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6561c0a2f3e56591 : q11EdgeS004G030082F03AtanSeries.hi = N3.frac (-1398112986100443641971652773882256251943758682960377057988363527872793529480862540172147942644901478515826165233756116965492965158164528302474224104993763259) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G030082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F03AtanSeries_exact : atser q11EdgeS004G030082F03AtanRatio = q11EdgeS004G030082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G030082F03AtanRatio q11EdgeS004G030082F03AtanDown q11EdgeS004G030082F03AtanUp q11EdgeS004G030082F03AtanH0 q11EdgeS004G030082F03AtanP6 q11EdgeS004G030082F03AtanSeries
    q11EdgeS004G030082F03AtanDown_exact q11EdgeS004G030082F03AtanUp_exact q11EdgeS004G030082F03AtanH0_exact q11EdgeS004G030082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082F03AtanDown = N3.frac (-40799338861) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G030082F03AtanUp = N3.frac (-81598677721) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G030082F03AtanH0 = N3.frac (8721800126865043581603791877871904151666086898687268190240538399002445456712369321399923034664642062207624065169101466477) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0a1ee193b82b9be4
  have hBridge7 : q11EdgeS004G030082F03AtanP6 = N3.frac (21273429417198496308191276649678918257649057110773099620336946975525922297074185953909304688572448193729590916769381281297359921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d0e5ea4b51d89769
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-40799338861 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40799338860 rfl
  have hBridge11 : q11EdgeS004G030082F03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-40799338861 : Int) * (8721800126865043581603791877871904151666086898687268190240538399002445456712369321399923034664642062207624065169101466477 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-355843678853879702701386210667815345035137417101414430960009939239983196556077862953976078790602180991282695972532517997687154862697 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G030082F03AtanDown * q11EdgeS004G030082F03AtanH0) = N3.frac (-355843678853879702701386210667815345035137417101414430960009939239983196556077862953976078790602180991282695972532517997687154862697) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G030082F03AtanDown) = N3.frac (40799338861) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-40799338861) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (40799338861 : Int) * (21273429417198496308191276649678918257649057110773099620336946975525922297074185953909304688572448193729590916769381281297359921 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (867941855527847192177553386034446972841743586279573305093437546652671177487885221589272249649963388204340955216181634284961349121559189981 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G030082F03AtanDown) * q11EdgeS004G030082F03AtanP6) = N3.frac (867941855527847192177553386034446972841743586279573305093437546652671177487885221589272249649963388204340955216181634284961349121559189981) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (867941855527847192177553386034446972841743586279573305093437546652671177487885221589272249649963388204340955216181634284961349121559189981 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (867941855527847192177553386034446972841743586279573305093437546652671177487885221589272249649963388204340955216181634284961349121559189981 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G030082F03AtanDown) * q11EdgeS004G030082F03AtanP6) / (13 : Rat)) = N3.frac (867941855527847192177553386034446972841743586279573305093437546652671177487885221589272249649963388204340955216181634284961349121559189981) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-355843678853879702701386210667815345035137417101414430960009939239983196556077862953976078790602180991282695972532517997687154862697 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (867941855527847192177553386034446972841743586279573305093437546652671177487885221589272249649963388204340955216181634284961349121559189981 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1398112986117615082034417620689297071589899826512181761834934954286800112799731359537794694231274102476775882527020553237810142755914226363978316785036513349 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G030082F03AtanDown * q11EdgeS004G030082F03AtanH0) - (((-q11EdgeS004G030082F03AtanDown) * q11EdgeS004G030082F03AtanP6) / (13 : Rat))) = N3.frac (-1398112986117615082034417620689297071589899826512181761834934954286800112799731359537794694231274102476775882527020553237810142755914226363978316785036513349) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-355843678853879702701386210667815345035137417101414430960009939239983196556077862953976078790602180991282695972532517997687154862697 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (867941855527847192177553386034446972841743586279573305093437546652671177487885221589272249649963388204340955216181634284961349121559189981 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1398112986117609067197358812708255281144934607794659968551882036843795815277533056526534703186688488820085808280740297154990494617188631581828904379849945019 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G030082F03AtanDown * q11EdgeS004G030082F03AtanH0) + (((-q11EdgeS004G030082F03AtanDown) * q11EdgeS004G030082F03AtanP6) / (13 : Rat))) = N3.frac (-1398112986117609067197358812708255281144934607794659968551882036843795815277533056526534703186688488820085808280740297154990494617188631581828904379849945019) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-81598677721 : Int) * 549755813888 - (-40799338861 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G030082F03AtanUp - q11EdgeS004G030082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-1398112986117609067197358812708255281144934607794659968551882036843795815277533056526534703186688488820085808280740297154990494617188631581828904379849945019 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1398112986100443641971652773882256251943758682960377057988363527872793529480862540172147942644901478515826165233756116965492965158164528302474224104993763259 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G030082F03AtanDown * q11EdgeS004G030082F03AtanH0) + (((-q11EdgeS004G030082F03AtanDown) * q11EdgeS004G030082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G030082F03AtanUp - q11EdgeS004G030082F03AtanDown)) = N3.frac (-1398112986100443641971652773882256251943758682960377057988363527872793529480862540172147942644901478515826165233756116965492965158164528302474224104993763259) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G030082F03AtanSeries.lo = N3.frac (-1398112986117615082034417620689297071589899826512181761834934954286800112799731359537794694231274102476775882527020553237810142755914226363978316785036513349) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0e2e09597e952986
  have hBridge53 : q11EdgeS004G030082F03AtanSeries.hi = N3.frac (-1398112986100443641971652773882256251943758682960377057988363527872793529480862540172147942644901478515826165233756116965492965158164528302474224104993763259) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6561c0a2f3e56591
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-1398112986117615082034417620689297071589899826512181761834934954286800112799731359537794694231274102476775882527020553237810142755914226363978316785036513349 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1398112986117615082034417620689297071589899826512181761834934954286800112799731359537794694231274102476775882527020553237810142755914226363978316785036513349 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G030082F03AtanDown * q11EdgeS004G030082F03AtanH0) - (((-q11EdgeS004G030082F03AtanDown) * q11EdgeS004G030082F03AtanP6) / (13 : Rat))) = q11EdgeS004G030082F03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-1398112986100443641971652773882256251943758682960377057988363527872793529480862540172147942644901478515826165233756116965492965158164528302474224104993763259 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1398112986100443641971652773882256251943758682960377057988363527872793529480862540172147942644901478515826165233756116965492965158164528302474224104993763259 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G030082F03AtanDown * q11EdgeS004G030082F03AtanH0) + (((-q11EdgeS004G030082F03AtanDown) * q11EdgeS004G030082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G030082F03AtanUp - q11EdgeS004G030082F03AtanDown)) = q11EdgeS004G030082F03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_aa2217df3e916e2c : q11EdgeS004G030082F03AtanShifted.lo = N3.frac (307608847168959129924113352459492037270842406124082580930454519311212003505980037282973381738845573856821052489184383824643710865942814969066774030128480751354616853689547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G030082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7a36755da29bfe85 : q11EdgeS004G030082F03AtanShifted.hi = N3.frac (307608847170596726064070019031090790011991892742560030349699350253441570633216516416834416168614046212098804795962571250122242742840659242781631289711644815542841549130549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G030082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F03AtanShifted_exact : atanS q11EdgeS004G030082F03AtanReduced = q11EdgeS004G030082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G030082F03AtanReduced q11EdgeS004G030082F03AtanRatio q11EdgeS004G030082F03AtanIndex q11EdgeS004G030082F03AtanSeries q11EdgeS004G030082F03AtanShifted
    q11EdgeS004G030082F03AtanIndex_exact q11EdgeS004G030082F03AtanRatio_exact q11EdgeS004G030082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G030082F03AtanSeries.lo = N3.frac (-1398112986117615082034417620689297071589899826512181761834934954286800112799731359537794694231274102476775882527020553237810142755914226363978316785036513349) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0e2e09597e952986
  have hBridge9 : q11EdgeS004G030082F03AtanSeries.hi = N3.frac (-1398112986100443641971652773882256251943758682960377057988363527872793529480862540172147942644901478515826165233756116965492965158164528302474224104993763259) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6561c0a2f3e56591
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1398112986117615082034417620689297071589899826512181761834934954286800112799731359537794694231274102476775882527020553237810142755914226363978316785036513349 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (307608847168959129924113352459492037270842406124082580930454519311212003505980037282973381738845573856821052489184383824643710865942814969066774030128480751354616853689547 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G030082F03AtanSeries.lo) = N3.frac (307608847168959129924113352459492037270842406124082580930454519311212003505980037282973381738845573856821052489184383824643710865942814969066774030128480751354616853689547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1398112986100443641971652773882256251943758682960377057988363527872793529480862540172147942644901478515826165233756116965492965158164528302474224104993763259 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (307608847170596726064070019031090790011991892742560030349699350253441570633216516416834416168614046212098804795962571250122242742840659242781631289711644815542841549130549 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G030082F03AtanSeries.hi) = N3.frac (307608847170596726064070019031090790011991892742560030349699350253441570633216516416834416168614046212098804795962571250122242742840659242781631289711644815542841549130549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G030082F03AtanShifted.lo = N3.frac (307608847168959129924113352459492037270842406124082580930454519311212003505980037282973381738845573856821052489184383824643710865942814969066774030128480751354616853689547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aa2217df3e916e2c
  have hBridge21 : q11EdgeS004G030082F03AtanShifted.hi = N3.frac (307608847170596726064070019031090790011991892742560030349699350253441570633216516416834416168614046212098804795962571250122242742840659242781631289711644815542841549130549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7a36755da29bfe85
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (307608847168959129924113352459492037270842406124082580930454519311212003505980037282973381738845573856821052489184383824643710865942814969066774030128480751354616853689547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (307608847168959129924113352459492037270842406124082580930454519311212003505980037282973381738845573856821052489184383824643710865942814969066774030128480751354616853689547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G030082F03AtanSeries.lo) = q11EdgeS004G030082F03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (307608847170596726064070019031090790011991892742560030349699350253441570633216516416834416168614046212098804795962571250122242742840659242781631289711644815542841549130549 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (307608847170596726064070019031090790011991892742560030349699350253441570633216516416834416168614046212098804795962571250122242742840659242781631289711644815542841549130549 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G030082F03AtanSeries.hi) = q11EdgeS004G030082F03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G030082F03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_f800f8d199094e57 : q11EdgeS004G030082F03AtanPositive.lo = N3.frac (2519707190239131903083020877925134607562401761301864598298711578295461890570970697036364552056469858998677174940103480313626440784958668809843340875646624733222407441609931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G030082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d93e144a92e738a8 : q11EdgeS004G030082F03AtanPositive.hi = N3.frac (2519707190240769499231977170957468327987556626942168170997472927851217449729596022585990378164647057264887355305281347472922214525047793808571027195356095409354429959637813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G030082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F03AtanPositive_exact : atanP q11EdgeS004G030082F03AtanMagnitude = q11EdgeS004G030082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G030082F03AtanMagnitude q11EdgeS004G030082F03AtanReduced q11EdgeS004G030082F03AtanShifted q11EdgeS004G030082F03AtanPositive
    q11EdgeS004G030082F03AtanReduced_exact q11EdgeS004G030082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082F03AtanMagnitude = N3.frac (33906751581101560621149) (5851776678550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5851776678550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5851776678549999999999 rfl
  have hInt7 : (1 : Int) * 5851776678550000000000 < (33906751581101560621149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28054974902551560621148 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G030082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G030082F03AtanShifted.lo = N3.frac (307608847168959129924113352459492037270842406124082580930454519311212003505980037282973381738845573856821052489184383824643710865942814969066774030128480751354616853689547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aa2217df3e916e2c
  have hBridge24 : q11EdgeS004G030082F03AtanShifted.hi = N3.frac (307608847170596726064070019031090790011991892742560030349699350253441570633216516416834416168614046212098804795962571250122242742840659242781631289711644815542841549130549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7a36755da29bfe85
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (307608847170596726064070019031090790011991892742560030349699350253441570633216516416834416168614046212098804795962571250122242742840659242781631289711644815542841549130549 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2519707190239131903083020877925134607562401761301864598298711578295461890570970697036364552056469858998677174940103480313626440784958668809843340875646624733222407441609931 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G030082F03AtanShifted.hi) = N3.frac (2519707190239131903083020877925134607562401761301864598298711578295461890570970697036364552056469858998677174940103480313626440784958668809843340875646624733222407441609931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (307608847168959129924113352459492037270842406124082580930454519311212003505980037282973381738845573856821052489184383824643710865942814969066774030128480751354616853689547 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2519707190240769499231977170957468327987556626942168170997472927851217449729596022585990378164647057264887355305281347472922214525047793808571027195356095409354429959637813 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G030082F03AtanShifted.lo) = N3.frac (2519707190240769499231977170957468327987556626942168170997472927851217449729596022585990378164647057264887355305281347472922214525047793808571027195356095409354429959637813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G030082F03AtanPositive.lo = N3.frac (2519707190239131903083020877925134607562401761301864598298711578295461890570970697036364552056469858998677174940103480313626440784958668809843340875646624733222407441609931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f800f8d199094e57
  have hBridge46 : q11EdgeS004G030082F03AtanPositive.hi = N3.frac (2519707190240769499231977170957468327987556626942168170997472927851217449729596022585990378164647057264887355305281347472922214525047793808571027195356095409354429959637813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d93e144a92e738a8
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2519707190239131903083020877925134607562401761301864598298711578295461890570970697036364552056469858998677174940103480313626440784958668809843340875646624733222407441609931 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2519707190239131903083020877925134607562401761301864598298711578295461890570970697036364552056469858998677174940103480313626440784958668809843340875646624733222407441609931 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G030082F03AtanShifted.hi) = q11EdgeS004G030082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2519707190240769499231977170957468327987556626942168170997472927851217449729596022585990378164647057264887355305281347472922214525047793808571027195356095409354429959637813 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2519707190240769499231977170957468327987556626942168170997472927851217449729596022585990378164647057264887355305281347472922214525047793808571027195356095409354429959637813 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G030082F03AtanShifted.lo) = q11EdgeS004G030082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G030082F03AtanValue_exact : atanI q11EdgeS004G030082F03AtanArgument = q11EdgeS004G030082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G030082F03AtanArgument q11EdgeS004G030082F03AtanMagnitude q11EdgeS004G030082F03AtanPositive q11EdgeS004G030082F03AtanValue
    q11EdgeS004G030082F03AtanMagnitude_exact q11EdgeS004G030082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082F03AtanArgument = N3.frac (33906751581101560621149) (5851776678550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5851776678550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5851776678549999999999 rfl
  have hInt7 : (0 : Int) * 5851776678550000000000 ≤ (33906751581101560621149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33906751581101560621149 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G030082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G030082F03AtanPositive.lo = N3.frac (2519707190239131903083020877925134607562401761301864598298711578295461890570970697036364552056469858998677174940103480313626440784958668809843340875646624733222407441609931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f800f8d199094e57
  have hBridge10 : q11EdgeS004G030082F03AtanPositive.hi = N3.frac (2519707190240769499231977170957468327987556626942168170997472927851217449729596022585990378164647057264887355305281347472922214525047793808571027195356095409354429959637813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d93e144a92e738a8
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1539201302601 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2519707190239131903083020877925134607562401761301864598298711578295461890570970697036364552056469858998677174940103480313626440784958668809843340875646624733222407441609931 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1581289641841049657759705512480225777928662922473031277601900167439175352455812900852593785372816869712787588476144544551643781790405711993618458490614951962030907857043456 rfl
  have hInt13 : (2519707190239131903083020877925134607562401761301864598298711578295461890570970697036364552056469858998677174940103480313626440784958668809843340875646624733222407441609931 : Int) * 1099511627776 < ((1539201302601 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 218635650305943879041370291884998877974640800232167128675869115713782983225932281333891826307119077050660784162111600450922030234855610395141106026761048037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS004G030082F03AtanPositive.lo) = N3.frac (1539201302601) 1099511627776 := root129_rdn_cert (1539201302601 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1539201302603 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2519707190240769499231977170957468327987556626942168170997472927851217449729596022585990378164647057264887355305281347472922214525047793808571027195356095409354429959637813 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1581920357072698836418725652831126219082112928571277620327460204347413702341081650596738503620721314808610043923077674351867344431756703946945748490498342237953751030693887 rfl
  have hInt17 : (2519707190240769499231977170957468327987556626942168170997472927851217449729596022585990378164647057264887355305281347472922214525047793808571027195356095409354429959637813 : Int) * 1099511627776 ≤ (1539201302603 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 218004935074294700382350151534098436821190794133920785950309078805544633340663531589747108059214631954838328715178470650698467593504618441813816026877657762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS004G030082F03AtanPositive.hi) = N3.frac (1539201302603) 1099511627776 := root129_rup_cert (1539201302603 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G030082F03AtanValue.lo = N3.frac (1539201302601) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G030082F03AtanValue.hi = N3.frac (1539201302603) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1539201302601 : Int) * 1099511627776 = (1539201302601 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G030082F03AtanPositive.lo) = q11EdgeS004G030082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1539201302603 : Int) * 1099511627776 = (1539201302603 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G030082F03AtanPositive.hi) = q11EdgeS004G030082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G030082F03 : EV := ⟨⟨((5547766317623 : Rat) / 1099511627776), ((86683848713 : Rat) / 17179869184)⟩, ⟨((3731284911653 : Rat) / 2199023255552), ((3731284911655 : Rat) / 2199023255552)⟩, ⟨((1539201302601 : Rat) / 1099511627776), ((1539201302603 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G030082F03AtU_exact : edge q11EdgeS004G030082F03U q11EdgeS004G030082Y = q11EdgeS004G030082F03 := by
  refine q11Edge082_exact q11EdgeS004G030082F03U q11EdgeS004G030082Y q11EdgeS004G030082F03LogArgument q11EdgeS004G030082F03AtanArgument q11EdgeS004G030082F03LogValue q11EdgeS004G030082F03AtanValue q11EdgeS004G030082F03
    q11EdgeS004G030082F03LogArgument_exact q11EdgeS004G030082F03AtanArgument_exact q11EdgeS004G030082F03LogValue_exact q11EdgeS004G030082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082F03U = N3.frac (33906751581101560621149) (6305973962953478005000) := rfl
  have hBridge5 : q11EdgeS004G030082Y = N3.frac (1170355335710000000) (1261194792590695601) := rfl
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
  have hInt17 : 0 < (6305973962953478005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6305973962953478004999 rfl
  have hInt18 : (0 : Int) * 6305973962953478005000 ≤ (33906751581101560621149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33906751581101560621149 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G030082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1261194792590695601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1261194792590695600 rfl
  have hInt22 : (0 : Int) * 1261194792590695601 ≤ (1170355335710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1170355335710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G030082F03LogValue.lo = N3.frac (3731284911653) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G030082F03LogValue.hi = N3.frac (3731284911655) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3731284911653 : Int) * (2199023255552 : Int) = (3731284911653 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F03LogValue.lo) = N3.frac (3731284911653) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3731284911655 : Int) * (2199023255552 : Int) = (3731284911655 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F03LogValue.hi) = N3.frac (3731284911655) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G030082F03AtanValue.lo = N3.frac (1539201302601) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G030082F03AtanValue.hi = N3.frac (1539201302603) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3731284911653 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1532261656101 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F03LogValue.lo) - (1 : Rat)) = N3.frac (1532261656101) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (13866983393440104243676326133760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (33906751581101560621149 : Int) * (1532261656101 : Int) * (13866983393440104243676326133760000 : Int) = (51954015330663877491237412985480049 : Int) * 6305973962953478005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G030082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F03LogValue.lo) - (1 : Rat))) = N3.frac (51954015330663877491237412985480049) (13866983393440104243676326133760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (10833580776125081440372129792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1170355335710000000 : Int) * (1539201302601 : Int) * (10833580776125081440372129792 : Int) = (14073534822116114462357109375 : Int) * 1261194792590695601 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G030082Y * q11EdgeS004G030082F03AtanValue.lo) = N3.frac (14073534822116114462357109375) (10833580776125081440372129792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (13866983393440104243676326133760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (10833580776125081440372129792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (13866983393440104243676326133760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((51954015330663877491237412985480049 : Int) * 10833580776125081440372129792 + (14073534822116114462357109375 : Int) * 13866983393440104243676326133760000) * (13866983393440104243676326133760000 : Int) = (69968139902972504003054512985480049 : Int) * 13866983393440104243676326133760000 * 10833580776125081440372129792 := rfl
  have hBridge57 : ((q11EdgeS004G030082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082F03AtanValue.lo)) = N3.frac (69968139902972504003054512985480049) (13866983393440104243676326133760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3731284911655 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1532261656103 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F03LogValue.hi) - (1 : Rat)) = N3.frac (1532261656103) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (13866983393440104243676326133760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (33906751581101560621149 : Int) * (1532261656103 : Int) * (13866983393440104243676326133760000 : Int) = (51954015330731690994399616106722347 : Int) * 6305973962953478005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G030082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F03LogValue.hi) - (1 : Rat))) = N3.frac (51954015330731690994399616106722347) (13866983393440104243676326133760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (10833580776125081440372129792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1170355335710000000 : Int) * (1539201302603 : Int) * (10833580776125081440372129792 : Int) = (14073534822134401264477578125 : Int) * 1261194792590695601 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G030082Y * q11EdgeS004G030082F03AtanValue.hi) = N3.frac (14073534822134401264477578125) (10833580776125081440372129792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (13866983393440104243676326133760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (10833580776125081440372129792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (13866983393440104243676326133760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((51954015330731690994399616106722347 : Int) * 10833580776125081440372129792 + (14073534822134401264477578125 : Int) * 13866983393440104243676326133760000) * (13866983393440104243676326133760000 : Int) = (69968139903063724612930916106722347 : Int) * 13866983393440104243676326133760000 * 10833580776125081440372129792 := rfl
  have hBridge77 : ((q11EdgeS004G030082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082F03AtanValue.hi)) = N3.frac (69968139903063724612930916106722347) (13866983393440104243676326133760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (13866983393440104243676326133760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5547766317623 : Int) * 13866983393440104243676326133760000 ≤ (69968139902972504003054512985480049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11696843219676329737182385509761024 rfl
  have hInt80 : (69968139902972504003054512985480049 : Int) * 1099511627776 < ((5547766317623 : Int)+1) * 13866983393440104243676326133760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2170140173763774506493940623998975 rfl
  have hBridge81 : (rdn ((q11EdgeS004G030082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082F03AtanValue.lo))) = N3.frac (5547766317623) 1099511627776 := root129_rdn_cert (5547766317623 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (13866983393440104243676326133760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5547766317632 : Int)-1) * 13866983393440104243676326133760000 < (69968139903063724612930916106722347 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1059097324078953796857933722550271 rfl
  have hInt84 : (69968139903063724612930916106722347 : Int) * 1099511627776 ≤ (5547766317632 : Int) * 13866983393440104243676326133760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12807886069361150446818392411209728 rfl
  have hBridge85 : (rup ((q11EdgeS004G030082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082F03AtanValue.hi))) = N3.frac (5547766317632) 1099511627776 := root129_rup_cert (5547766317632 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G030082F03.g.lo = N3.frac (5547766317623) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5547766317623 : Int) * 1099511627776 = (5547766317623 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G030082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082F03AtanValue.lo))) = q11EdgeS004G030082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G030082F03.g.hi = N3.frac (86683848713) (17179869184) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5547766317632 : Int) * 17179869184 = (86683848713 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G030082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082F03AtanValue.hi))) = q11EdgeS004G030082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G030082F03.l.lo = N3.frac (3731284911653) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3731284911653 : Int) * 2199023255552 = (3731284911653 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F03LogValue.lo) = q11EdgeS004G030082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G030082F03.l.hi = N3.frac (3731284911655) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3731284911655 : Int) * 2199023255552 = (3731284911655 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F03LogValue.hi) = q11EdgeS004G030082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G030082F03.a.lo = N3.frac (1539201302601) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1539201302601 : Int) * 1099511627776 = (1539201302601 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G030082F03AtanValue.lo = q11EdgeS004G030082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G030082F03.a.hi = N3.frac (1539201302603) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1539201302603 : Int) * 1099511627776 = (1539201302603 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G030082F03AtanValue.hi = q11EdgeS004G030082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G030082F03_exact : edge (q11EdgeS004G030082X + frequencyEdge 3) q11EdgeS004G030082Y = q11EdgeS004G030082F03 := by
  rw [q11EdgeS004G030082F03U_exact]
  exact q11EdgeS004G030082F03AtU_exact

end Li2Lean.P0.Q11Data
end
