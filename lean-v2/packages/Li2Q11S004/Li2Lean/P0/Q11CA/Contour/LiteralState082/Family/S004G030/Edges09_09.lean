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
def q11EdgeS004G030082F00U : Rat := ((14988829692241126606149 : Rat) / 6305973962953478005000)
def q11EdgeS004G030082F00LogArgument : Rat := ((258908305838630896161715283992408934964610201 : Rat) / 39765307621447192390648531926018780025000000)
def q11EdgeS004G030082F00AtanArgument : Rat := ((14988829692241126606149 : Rat) / 5851776678550000000000)
theorem q11EdgeS004G030082F00U_exact : q11EdgeS004G030082X + frequencyEdge 0 = q11EdgeS004G030082F00U := by
  have hBridge1 : q11EdgeS004G030082X = N3.frac (11835842710764387603649) (6305973962953478005000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11835842710764387603649 : Int) * 2 + (1 : Int) * 6305973962953478005000) * (6305973962953478005000 : Int) = (14988829692241126606149 : Int) * 6305973962953478005000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G030082X + frequencyEdge 0) = N3.frac (14988829692241126606149) (6305973962953478005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G030082F00U = N3.frac (14988829692241126606149) (6305973962953478005000) := rfl
  have hInt9 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14988829692241126606149 : Int) * 6305973962953478005000 = (14988829692241126606149 : Int) * 6305973962953478005000 := rfl
  have hBridge12 : (q11EdgeS004G030082X + frequencyEdge 0) = q11EdgeS004G030082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G030082F00LogArgument_exact : q11EdgeS004G030082F00U ^ 2 + q11EdgeS004G030082Y ^ 2 = q11EdgeS004G030082F00LogArgument := by
  have hBridge1 : q11EdgeS004G030082F00U = N3.frac (14988829692241126606149) (6305973962953478005000) := rfl
  have hInt2 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14988829692241126606149 : Int) * (14988829692241126606149 : Int) * (39765307621447192390648531926018780025000000 : Int) = (224665015543009226131612783992408934964610201 : Int) * 6305973962953478005000 * 6305973962953478005000 := rfl
  have hBridge6 : (q11EdgeS004G030082F00U * q11EdgeS004G030082F00U) = N3.frac (224665015543009226131612783992408934964610201) (39765307621447192390648531926018780025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F00U ^ 2) = (q11EdgeS004G030082F00U * q11EdgeS004G030082F00U) := pow_two q11EdgeS004G030082F00U
  have hBridge8 : (q11EdgeS004G030082F00U ^ 2) = N3.frac (224665015543009226131612783992408934964610201) (39765307621447192390648531926018780025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((224665015543009226131612783992408934964610201 : Int) * 1590612304857887695625941277040751201 + (1369731611824866801204100000000000000 : Int) * 39765307621447192390648531926018780025000000) * (39765307621447192390648531926018780025000000 : Int) = (258908305838630896161715283992408934964610201 : Int) * 39765307621447192390648531926018780025000000 * 1590612304857887695625941277040751201 := rfl
  have hBridge21 : ((q11EdgeS004G030082F00U ^ 2) + (q11EdgeS004G030082Y ^ 2)) = N3.frac (258908305838630896161715283992408934964610201) (39765307621447192390648531926018780025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G030082F00LogArgument = N3.frac (258908305838630896161715283992408934964610201) (39765307621447192390648531926018780025000000) := rfl
  have hInt23 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (258908305838630896161715283992408934964610201 : Int) * 39765307621447192390648531926018780025000000 = (258908305838630896161715283992408934964610201 : Int) * 39765307621447192390648531926018780025000000 := rfl
  have hBridge26 : ((q11EdgeS004G030082F00U ^ 2) + (q11EdgeS004G030082Y ^ 2)) = q11EdgeS004G030082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G030082F00AtanArgument_exact : q11EdgeS004G030082F00U / q11EdgeS004G030082Y = q11EdgeS004G030082F00AtanArgument := by
  have hBridge1 : q11EdgeS004G030082F00U = N3.frac (14988829692241126606149) (6305973962953478005000) := rfl
  have hBridge2 : q11EdgeS004G030082Y = N3.frac (1170355335710000000) (1261194792590695601) := rfl
  have hInt3 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1170355335710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14988829692241126606149 : Int) * 1261194792590695601 * (5851776678550000000000 : Int) = (14988829692241126606149 : Int) * 6305973962953478005000 * (1170355335710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G030082F00U / q11EdgeS004G030082Y) = N3.frac (14988829692241126606149) (5851776678550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G030082F00AtanArgument = N3.frac (14988829692241126606149) (5851776678550000000000) := rfl
  have hInt10 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14988829692241126606149 : Int) * 5851776678550000000000 = (14988829692241126606149 : Int) * 5851776678550000000000 := rfl
  have hBridge13 : (q11EdgeS004G030082F00U / q11EdgeS004G030082Y) = q11EdgeS004G030082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G030082F00LogK : Int := 3
def q11EdgeS004G030082F00LogDown : Rat := ((447426270889 : Rat) / 549755813888)
def q11EdgeS004G030082F00LogUp : Rat := ((894852541779 : Rat) / 1099511627776)
def q11EdgeS004G030082F00LogY : Rat := ((-102329542999 : Rat) / 997182084777)
theorem q11EdgeS004G030082F00LogK_exact : logRed q11EdgeS004G030082F00LogArgument = q11EdgeS004G030082F00LogK := by
  have hBridge1 : q11EdgeS004G030082F00LogArgument = N3.frac (258908305838630896161715283992408934964610201) (39765307621447192390648531926018780025000000) := rfl
  have hInt2 : (39765307621447192390648531926018780025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-15241737462386295514667361615329409003570199 : Int) * 258908305838630896161715283992408934964610201 + (99237568133265534149671676158285215736049015 : Int) * 39765307621447192390648531926018780025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G030082F00LogArgument.num = (258908305838630896161715283992408934964610201 : Int) ∧ q11EdgeS004G030082F00LogArgument.den = (39765307621447192390648531926018780025000000 : Nat) := N3.canonical hInt2 (-15241737462386295514667361615329409003570199) (99237568133265534149671676158285215736049015) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 258908305838630896161715283992408934964610201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (258908305838630896161715283992408934964610201 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 258908305838630896161715283992408934964610201 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 39765307621447192390648531926018780025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (39765307621447192390648531926018780025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 39765307621447192390648531926018780025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (318122460971577539125188255408150240200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (258908305838630896161715283992408934964610201 : Int) * 1 * (318122460971577539125188255408150240200000000 : Int) = (258908305838630896161715283992408934964610201 : Int) * 39765307621447192390648531926018780025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS004G030082F00LogArgument / pow2z (3 : Int)) = N3.frac (258908305838630896161715283992408934964610201) (318122460971577539125188255408150240200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (318122460971577539125188255408150240200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 318122460971577539125188255408150240199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (258908305838630896161715283992408934964610201 : Int) * 3 ≤ (4 : Int) * 318122460971577539125188255408150240200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 495764926370417468015607169655374155906169397 rfl
  have hBridge42 : (q11EdgeS004G030082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (318122460971577539125188255408150240200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 318122460971577539125188255408150240199999999 rfl
  have hInt45 : (2 : Int) * 318122460971577539125188255408150240200000000 ≤ (258908305838630896161715283992408934964610201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 140479995572737610234769341160926324493830603 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G030082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS004G030082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G030082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 258908305838630896161715283992408934964610201 : Int) - (Nat.log2 39765307621447192390648531926018780025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G030082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS004G030082F00LogDown_exact : rdn (q11EdgeS004G030082F00LogArgument / pow2z q11EdgeS004G030082F00LogK) = q11EdgeS004G030082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G030082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G030082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G030082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082F00LogArgument = N3.frac (258908305838630896161715283992408934964610201) (39765307621447192390648531926018780025000000) := rfl
  have hInt10 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (318122460971577539125188255408150240200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (258908305838630896161715283992408934964610201 : Int) * 1 * (318122460971577539125188255408150240200000000 : Int) = (258908305838630896161715283992408934964610201 : Int) * 39765307621447192390648531926018780025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082F00LogArgument / pow2z q11EdgeS004G030082F00LogK) = N3.frac (258908305838630896161715283992408934964610201) (318122460971577539125188255408150240200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (318122460971577539125188255408150240200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (894852541778 : Int) * 318122460971577539125188255408150240200000000 ≤ (258908305838630896161715283992408934964610201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 270737121424249540014966850113847979244542976 rfl
  have hInt18 : (258908305838630896161715283992408934964610201 : Int) * 1099511627776 < ((894852541778 : Int)+1) * 318122460971577539125188255408150240200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47385339547327999110221405294302260955457023 rfl
  have hBridge19 : (rdn (q11EdgeS004G030082F00LogArgument / pow2z q11EdgeS004G030082F00LogK)) = N3.frac (894852541778) 1099511627776 := root129_rdn_cert (894852541778 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G030082F00LogDown = N3.frac (447426270889) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (894852541778 : Int) * 549755813888 = (447426270889 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G030082F00LogArgument / pow2z q11EdgeS004G030082F00LogK)) = q11EdgeS004G030082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G030082F00LogUp_exact : rup (q11EdgeS004G030082F00LogArgument / pow2z q11EdgeS004G030082F00LogK) = q11EdgeS004G030082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G030082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G030082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G030082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082F00LogArgument = N3.frac (258908305838630896161715283992408934964610201) (39765307621447192390648531926018780025000000) := rfl
  have hInt10 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (318122460971577539125188255408150240200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (258908305838630896161715283992408934964610201 : Int) * 1 * (318122460971577539125188255408150240200000000 : Int) = (258908305838630896161715283992408934964610201 : Int) * 39765307621447192390648531926018780025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082F00LogArgument / pow2z q11EdgeS004G030082F00LogK) = N3.frac (258908305838630896161715283992408934964610201) (318122460971577539125188255408150240200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (318122460971577539125188255408150240200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((894852541779 : Int)-1) * 318122460971577539125188255408150240200000000 < (258908305838630896161715283992408934964610201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 270737121424249540014966850113847979244542975 rfl
  have hInt18 : (258908305838630896161715283992408934964610201 : Int) * 1099511627776 ≤ (894852541779 : Int) * 318122460971577539125188255408150240200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47385339547327999110221405294302260955457024 rfl
  have hBridge19 : (rup (q11EdgeS004G030082F00LogArgument / pow2z q11EdgeS004G030082F00LogK)) = N3.frac (894852541779) 1099511627776 := root129_rup_cert (894852541779 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G030082F00LogUp = N3.frac (894852541779) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (894852541779 : Int) * 1099511627776 = (894852541779 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G030082F00LogArgument / pow2z q11EdgeS004G030082F00LogK)) = q11EdgeS004G030082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G030082F00LogY_exact : logCoordinate q11EdgeS004G030082F00LogDown = q11EdgeS004G030082F00LogY := by
  have hBridge1 : q11EdgeS004G030082F00LogDown = N3.frac (447426270889) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((447426270889 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-102329542999 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G030082F00LogDown - (1 : Rat)) = N3.frac (-102329542999) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((447426270889 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (997182084777 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G030082F00LogDown + (1 : Rat)) = N3.frac (997182084777) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (997182084777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (997182084777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-102329542999 : Int) * 549755813888 * (997182084777 : Int) = (-102329542999 : Int) * 549755813888 * (997182084777 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G030082F00LogDown - (1 : Rat)) / (q11EdgeS004G030082F00LogDown + (1 : Rat))) = N3.frac (-102329542999) (997182084777) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G030082F00LogDown = ((q11EdgeS004G030082F00LogDown - (1 : Rat)) / (q11EdgeS004G030082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G030082F00LogDown = N3.frac (-102329542999) (997182084777) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G030082F00LogY = N3.frac (-102329542999) (997182084777) := rfl
  have hInt23 : (997182084777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (997182084777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-102329542999 : Int) * 997182084777 = (-102329542999 : Int) * 997182084777 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G030082F00LogDown = q11EdgeS004G030082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G030082F00LogH0 : Rat := ((125203252614808378884455872243704974953406290206582212471380699230361292826952393091111128023450644456815537972467945609796 : Rat) / 124762523131102649744631756086217039436105506718259555202693105704531475342998173713977021320173385536695783610743095004955)
def q11EdgeS004G030082F00LogH1 : Rat := ((42089138406571626915557305655276791994495676882750896872539302024098096444702884559739633112930841 : Rat) / 125468646848897766120304517017126984931643779421582764962307928014471128240666113679598015685628395)
def q11EdgeS004G030082F00LogH2 : Rat := ((25427141256381708672484187196252431256096467539925141260393256912712057376 : Rat) / 126178767044900595947461659490968140962688737463436124690053470585024077755)
def q11EdgeS004G030082F00LogH3 : Rat := ((3655462090210324810970049106414185353721890838365 : Rat) / 25378581267629504734563594845724186858513784298319)
def q11EdgeS004G030082F00LogH4 : Rat := ((408605008538359328731964 : Rat) / 3646031070734081388845673)
def q11EdgeS004G030082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G030082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G030082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G030082F00LogP1 : Rat := ((10471335370384189914001 : Rat) / 994372110200204015139729)
def q11EdgeS004G030082F00LogP2 : Rat := ((109648864439058999770699460920760095775828001 : Rat) / 988775893544006677970010188794448838643394193441)
def q11EdgeS004G030082F00LogP3 : Rat := ((1148170032523179701614896539006758062792779219379363253078757742001 : Rat) / 983211171778446202188012931098453046462509642572229543039377692870317489)
def q11EdgeS004G030082F00LogP4 : Rat := ((12022873472775137300439718030394546314096228942590287086218994820270873410749277135656001 : Rat) / 977677767653748826911463768964625856610211268220125441264737101411463336940255431269594927420481)
def q11EdgeS004G030082F00LogP5 : Rat := ((125895540249124093996251120178764050443480941562675414315871369589181566219023975179727893755775964634909570001 : Rat) / 972175504917682985023104592879613294307315636765658871709296927567777729945440314654366399897454952233993119044751389649)
def q11EdgeS004G030082F00LogP6 : Rat := ((1318294423584279533763569421918009482571165445592497506605234998727030969433108670803148108614915818298010149853070960431096079484001 : Rat) / 966704208309945245633536401997845380518148812992838508154826319328288215548159307116707134143349984749770983920160748686544106805563307659265121)
theorem q11EdgeS004G030082F00LogH6_exact : hsum (q11EdgeS004G030082F00LogY ^ 2) 6 0 = q11EdgeS004G030082F00LogH6 := by
  have hBridge1 : q11EdgeS004G030082F00LogY = N3.frac (-102329542999) (997182084777) := rfl
  have hInt2 : (997182084777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (997182084777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (994372110200204015139729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102329542999 : Int) * (-102329542999 : Int) * (994372110200204015139729 : Int) = (10471335370384189914001 : Int) * 997182084777 * 997182084777 := rfl
  have hBridge6 : (q11EdgeS004G030082F00LogY * q11EdgeS004G030082F00LogY) = N3.frac (10471335370384189914001) (994372110200204015139729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F00LogY ^ 2) = (q11EdgeS004G030082F00LogY * q11EdgeS004G030082F00LogY) := pow_two q11EdgeS004G030082F00LogY
  have hBridge8 : (q11EdgeS004G030082F00LogY ^ 2) = N3.frac (10471335370384189914001) (994372110200204015139729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G030082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G030082F00LogH5_exact : hsum (q11EdgeS004G030082F00LogY ^ 2) 5 1 = q11EdgeS004G030082F00LogH5 := by
  have hBridge1 : q11EdgeS004G030082F00LogY = N3.frac (-102329542999) (997182084777) := rfl
  have hInt2 : (997182084777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (997182084777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (994372110200204015139729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102329542999 : Int) * (-102329542999 : Int) * (994372110200204015139729 : Int) = (10471335370384189914001 : Int) * 997182084777 * 997182084777 := rfl
  have hBridge6 : (q11EdgeS004G030082F00LogY * q11EdgeS004G030082F00LogY) = N3.frac (10471335370384189914001) (994372110200204015139729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F00LogY ^ 2) = (q11EdgeS004G030082F00LogY * q11EdgeS004G030082F00LogY) := pow_two q11EdgeS004G030082F00LogY
  have hBridge8 : (q11EdgeS004G030082F00LogY ^ 2) = N3.frac (10471335370384189914001) (994372110200204015139729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (994372110200204015139729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10471335370384189914001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 994372110200204015139729 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G030082F00LogY ^ 2) * q11EdgeS004G030082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G030082F00LogY ^ 2) * q11EdgeS004G030082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G030082F00LogY ^ 2) * q11EdgeS004G030082F00LogH6)) = q11EdgeS004G030082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082F00LogY ^ 2) 5 0 q11EdgeS004G030082F00LogH6 q11EdgeS004G030082F00LogH5 q11EdgeS004G030082F00LogH6_exact hBridge32
theorem q11EdgeS004G030082F00LogH4_exact : hsum (q11EdgeS004G030082F00LogY ^ 2) 4 2 = q11EdgeS004G030082F00LogH4 := by
  have hBridge1 : q11EdgeS004G030082F00LogY = N3.frac (-102329542999) (997182084777) := rfl
  have hInt2 : (997182084777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (997182084777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (994372110200204015139729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102329542999 : Int) * (-102329542999 : Int) * (994372110200204015139729 : Int) = (10471335370384189914001 : Int) * 997182084777 * 997182084777 := rfl
  have hBridge6 : (q11EdgeS004G030082F00LogY * q11EdgeS004G030082F00LogY) = N3.frac (10471335370384189914001) (994372110200204015139729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F00LogY ^ 2) = (q11EdgeS004G030082F00LogY * q11EdgeS004G030082F00LogY) := pow_two q11EdgeS004G030082F00LogY
  have hBridge8 : (q11EdgeS004G030082F00LogY ^ 2) = N3.frac (10471335370384189914001) (994372110200204015139729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082F00LogH4 = N3.frac (408605008538359328731964) (3646031070734081388845673) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (994372110200204015139729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10938093212202244166537019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10471335370384189914001 : Int) * (1 : Int) * (10938093212202244166537019 : Int) = (10471335370384189914001 : Int) * 994372110200204015139729 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G030082F00LogY ^ 2) * q11EdgeS004G030082F00LogH5) = N3.frac (10471335370384189914001) (10938093212202244166537019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10938093212202244166537019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3646031070734081388845673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10938093212202244166537019 + (10471335370384189914001 : Int) * 9) * (3646031070734081388845673 : Int) = (408605008538359328731964 : Int) * 9 * 10938093212202244166537019 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G030082F00LogY ^ 2) * q11EdgeS004G030082F00LogH5)) = N3.frac (408605008538359328731964) (3646031070734081388845673) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3646031070734081388845673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3646031070734081388845673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (408605008538359328731964 : Int) * 3646031070734081388845673 = (408605008538359328731964 : Int) * 3646031070734081388845673 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G030082F00LogY ^ 2) * q11EdgeS004G030082F00LogH5)) = q11EdgeS004G030082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082F00LogY ^ 2) 4 1 q11EdgeS004G030082F00LogH5 q11EdgeS004G030082F00LogH4 q11EdgeS004G030082F00LogH5_exact hBridge32
theorem q11EdgeS004G030082F00LogH3_exact : hsum (q11EdgeS004G030082F00LogY ^ 2) 3 3 = q11EdgeS004G030082F00LogH3 := by
  have hBridge1 : q11EdgeS004G030082F00LogY = N3.frac (-102329542999) (997182084777) := rfl
  have hInt2 : (997182084777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (997182084777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (994372110200204015139729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102329542999 : Int) * (-102329542999 : Int) * (994372110200204015139729 : Int) = (10471335370384189914001 : Int) * 997182084777 * 997182084777 := rfl
  have hBridge6 : (q11EdgeS004G030082F00LogY * q11EdgeS004G030082F00LogY) = N3.frac (10471335370384189914001) (994372110200204015139729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F00LogY ^ 2) = (q11EdgeS004G030082F00LogY * q11EdgeS004G030082F00LogY) := pow_two q11EdgeS004G030082F00LogY
  have hBridge8 : (q11EdgeS004G030082F00LogY ^ 2) = N3.frac (10471335370384189914001) (994372110200204015139729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082F00LogH3 = N3.frac (3655462090210324810970049106414185353721890838365) (25378581267629504734563594845724186858513784298319) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082F00LogH4 = N3.frac (408605008538359328731964) (3646031070734081388845673) := rfl
  have hInt19 : (994372110200204015139729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3646031070734081388845673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3625511609661357819223370692246312408359112042617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10471335370384189914001 : Int) * (408605008538359328731964 : Int) * (3625511609661357819223370692246312408359112042617 : Int) = (4278640078423855963811202023981849337539827964 : Int) * 994372110200204015139729 * 3646031070734081388845673 := rfl
  have hBridge23 : ((q11EdgeS004G030082F00LogY ^ 2) * q11EdgeS004G030082F00LogH4) = N3.frac (4278640078423855963811202023981849337539827964) (3625511609661357819223370692246312408359112042617) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3625511609661357819223370692246312408359112042617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25378581267629504734563594845724186858513784298319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3625511609661357819223370692246312408359112042617 + (4278640078423855963811202023981849337539827964 : Int) * 7) * (25378581267629504734563594845724186858513784298319 : Int) = (3655462090210324810970049106414185353721890838365 : Int) * 7 * 3625511609661357819223370692246312408359112042617 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G030082F00LogY ^ 2) * q11EdgeS004G030082F00LogH4)) = N3.frac (3655462090210324810970049106414185353721890838365) (25378581267629504734563594845724186858513784298319) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25378581267629504734563594845724186858513784298319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25378581267629504734563594845724186858513784298319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3655462090210324810970049106414185353721890838365 : Int) * 25378581267629504734563594845724186858513784298319 = (3655462090210324810970049106414185353721890838365 : Int) * 25378581267629504734563594845724186858513784298319 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G030082F00LogY ^ 2) * q11EdgeS004G030082F00LogH4)) = q11EdgeS004G030082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082F00LogY ^ 2) 3 2 q11EdgeS004G030082F00LogH4 q11EdgeS004G030082F00LogH3 q11EdgeS004G030082F00LogH4_exact hBridge32
theorem q11EdgeS004G030082F00LogH2_exact : hsum (q11EdgeS004G030082F00LogY ^ 2) 2 4 = q11EdgeS004G030082F00LogH2 := by
  have hBridge1 : q11EdgeS004G030082F00LogY = N3.frac (-102329542999) (997182084777) := rfl
  have hInt2 : (997182084777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (997182084777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (994372110200204015139729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102329542999 : Int) * (-102329542999 : Int) * (994372110200204015139729 : Int) = (10471335370384189914001 : Int) * 997182084777 * 997182084777 := rfl
  have hBridge6 : (q11EdgeS004G030082F00LogY * q11EdgeS004G030082F00LogY) = N3.frac (10471335370384189914001) (994372110200204015139729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F00LogY ^ 2) = (q11EdgeS004G030082F00LogY * q11EdgeS004G030082F00LogY) := pow_two q11EdgeS004G030082F00LogY
  have hBridge8 : (q11EdgeS004G030082F00LogY ^ 2) = N3.frac (10471335370384189914001) (994372110200204015139729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082F00LogH2 = N3.frac (25427141256381708672484187196252431256096467539925141260393256912712057376) (126178767044900595947461659490968140962688737463436124690053470585024077755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082F00LogH3 = N3.frac (3655462090210324810970049106414185353721890838365) (25378581267629504734563594845724186858513784298319) := rfl
  have hInt19 : (994372110200204015139729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25378581267629504734563594845724186858513784298319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25235753408980119189492331898193628192537747492687224938010694117004815551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10471335370384189914001 : Int) * (3655462090210324810970049106414185353721890838365 : Int) * (25235753408980119189492331898193628192537747492687224938010694117004815551 : Int) = (38277569480317896598371059611760612711744009447583264476512559141448365 : Int) * 994372110200204015139729 * 25378581267629504734563594845724186858513784298319 := rfl
  have hBridge23 : ((q11EdgeS004G030082F00LogY ^ 2) * q11EdgeS004G030082F00LogH3) = N3.frac (38277569480317896598371059611760612711744009447583264476512559141448365) (25235753408980119189492331898193628192537747492687224938010694117004815551) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25235753408980119189492331898193628192537747492687224938010694117004815551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (126178767044900595947461659490968140962688737463436124690053470585024077755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 25235753408980119189492331898193628192537747492687224938010694117004815551 + (38277569480317896598371059611760612711744009447583264476512559141448365 : Int) * 5) * (126178767044900595947461659490968140962688737463436124690053470585024077755 : Int) = (25427141256381708672484187196252431256096467539925141260393256912712057376 : Int) * 5 * 25235753408980119189492331898193628192537747492687224938010694117004815551 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G030082F00LogY ^ 2) * q11EdgeS004G030082F00LogH3)) = N3.frac (25427141256381708672484187196252431256096467539925141260393256912712057376) (126178767044900595947461659490968140962688737463436124690053470585024077755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (126178767044900595947461659490968140962688737463436124690053470585024077755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (126178767044900595947461659490968140962688737463436124690053470585024077755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25427141256381708672484187196252431256096467539925141260393256912712057376 : Int) * 126178767044900595947461659490968140962688737463436124690053470585024077755 = (25427141256381708672484187196252431256096467539925141260393256912712057376 : Int) * 126178767044900595947461659490968140962688737463436124690053470585024077755 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G030082F00LogY ^ 2) * q11EdgeS004G030082F00LogH3)) = q11EdgeS004G030082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082F00LogY ^ 2) 2 3 q11EdgeS004G030082F00LogH3 q11EdgeS004G030082F00LogH2 q11EdgeS004G030082F00LogH3_exact hBridge32
theorem q11EdgeS004G030082F00LogH1_exact : hsum (q11EdgeS004G030082F00LogY ^ 2) 1 5 = q11EdgeS004G030082F00LogH1 := by
  have hBridge1 : q11EdgeS004G030082F00LogY = N3.frac (-102329542999) (997182084777) := rfl
  have hInt2 : (997182084777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (997182084777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (994372110200204015139729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102329542999 : Int) * (-102329542999 : Int) * (994372110200204015139729 : Int) = (10471335370384189914001 : Int) * 997182084777 * 997182084777 := rfl
  have hBridge6 : (q11EdgeS004G030082F00LogY * q11EdgeS004G030082F00LogY) = N3.frac (10471335370384189914001) (994372110200204015139729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F00LogY ^ 2) = (q11EdgeS004G030082F00LogY * q11EdgeS004G030082F00LogY) := pow_two q11EdgeS004G030082F00LogY
  have hBridge8 : (q11EdgeS004G030082F00LogY ^ 2) = N3.frac (10471335370384189914001) (994372110200204015139729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082F00LogH1 = N3.frac (42089138406571626915557305655276791994495676882750896872539302024098096444702884559739633112930841) (125468646848897766120304517017126984931643779421582764962307928014471128240666113679598015685628395) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082F00LogH2 = N3.frac (25427141256381708672484187196252431256096467539925141260393256912712057376) (126178767044900595947461659490968140962688737463436124690053470585024077755) := rfl
  have hInt19 : (994372110200204015139729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (126178767044900595947461659490968140962688737463436124690053470585024077755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (125468646848897766120304517017126984931643779421582764962307928014471128240666113679598015685628395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10471335370384189914001 : Int) * (25427141256381708672484187196252431256096467539925141260393256912712057376 : Int) * (125468646848897766120304517017126984931643779421582764962307928014471128240666113679598015685628395 : Int) = (266256123605704875455799982901130350614417075556641885103326019274387031147513333206961217721376 : Int) * 994372110200204015139729 * 126178767044900595947461659490968140962688737463436124690053470585024077755 := rfl
  have hBridge23 : ((q11EdgeS004G030082F00LogY ^ 2) * q11EdgeS004G030082F00LogH2) = N3.frac (266256123605704875455799982901130350614417075556641885103326019274387031147513333206961217721376) (125468646848897766120304517017126984931643779421582764962307928014471128240666113679598015685628395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (125468646848897766120304517017126984931643779421582764962307928014471128240666113679598015685628395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (125468646848897766120304517017126984931643779421582764962307928014471128240666113679598015685628395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 125468646848897766120304517017126984931643779421582764962307928014471128240666113679598015685628395 + (266256123605704875455799982901130350614417075556641885103326019274387031147513333206961217721376 : Int) * 3) * (125468646848897766120304517017126984931643779421582764962307928014471128240666113679598015685628395 : Int) = (42089138406571626915557305655276791994495676882750896872539302024098096444702884559739633112930841 : Int) * 3 * 125468646848897766120304517017126984931643779421582764962307928014471128240666113679598015685628395 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G030082F00LogY ^ 2) * q11EdgeS004G030082F00LogH2)) = N3.frac (42089138406571626915557305655276791994495676882750896872539302024098096444702884559739633112930841) (125468646848897766120304517017126984931643779421582764962307928014471128240666113679598015685628395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (125468646848897766120304517017126984931643779421582764962307928014471128240666113679598015685628395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (125468646848897766120304517017126984931643779421582764962307928014471128240666113679598015685628395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42089138406571626915557305655276791994495676882750896872539302024098096444702884559739633112930841 : Int) * 125468646848897766120304517017126984931643779421582764962307928014471128240666113679598015685628395 = (42089138406571626915557305655276791994495676882750896872539302024098096444702884559739633112930841 : Int) * 125468646848897766120304517017126984931643779421582764962307928014471128240666113679598015685628395 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G030082F00LogY ^ 2) * q11EdgeS004G030082F00LogH2)) = q11EdgeS004G030082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082F00LogY ^ 2) 1 4 q11EdgeS004G030082F00LogH2 q11EdgeS004G030082F00LogH1 q11EdgeS004G030082F00LogH2_exact hBridge32
theorem q11EdgeS004G030082F00LogH0_exact : hsum (q11EdgeS004G030082F00LogY ^ 2) 0 6 = q11EdgeS004G030082F00LogH0 := by
  have hBridge1 : q11EdgeS004G030082F00LogY = N3.frac (-102329542999) (997182084777) := rfl
  have hInt2 : (997182084777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (997182084777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (994372110200204015139729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102329542999 : Int) * (-102329542999 : Int) * (994372110200204015139729 : Int) = (10471335370384189914001 : Int) * 997182084777 * 997182084777 := rfl
  have hBridge6 : (q11EdgeS004G030082F00LogY * q11EdgeS004G030082F00LogY) = N3.frac (10471335370384189914001) (994372110200204015139729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F00LogY ^ 2) = (q11EdgeS004G030082F00LogY * q11EdgeS004G030082F00LogY) := pow_two q11EdgeS004G030082F00LogY
  have hBridge8 : (q11EdgeS004G030082F00LogY ^ 2) = N3.frac (10471335370384189914001) (994372110200204015139729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082F00LogH0 = N3.frac (125203252614808378884455872243704974953406290206582212471380699230361292826952393091111128023450644456815537972467945609796) (124762523131102649744631756086217039436105506718259555202693105704531475342998173713977021320173385536695783610743095004955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082F00LogH1 = N3.frac (42089138406571626915557305655276791994495676882750896872539302024098096444702884559739633112930841) (125468646848897766120304517017126984931643779421582764962307928014471128240666113679598015685628395) := rfl
  have hInt19 : (994372110200204015139729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (125468646848897766120304517017126984931643779421582764962307928014471128240666113679598015685628395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (124762523131102649744631756086217039436105506718259555202693105704531475342998173713977021320173385536695783610743095004955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10471335370384189914001 : Int) * (42089138406571626915557305655276791994495676882750896872539302024098096444702884559739633112930841 : Int) * (124762523131102649744631756086217039436105506718259555202693105704531475342998173713977021320173385536695783610743095004955 : Int) = (440729483705729139824116157487935517300783488322657268687593525829817483954219377134106703277258920119754361724850604841 : Int) * 994372110200204015139729 * 125468646848897766120304517017126984931643779421582764962307928014471128240666113679598015685628395 := rfl
  have hBridge23 : ((q11EdgeS004G030082F00LogY ^ 2) * q11EdgeS004G030082F00LogH1) = N3.frac (440729483705729139824116157487935517300783488322657268687593525829817483954219377134106703277258920119754361724850604841) (124762523131102649744631756086217039436105506718259555202693105704531475342998173713977021320173385536695783610743095004955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (124762523131102649744631756086217039436105506718259555202693105704531475342998173713977021320173385536695783610743095004955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (124762523131102649744631756086217039436105506718259555202693105704531475342998173713977021320173385536695783610743095004955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 124762523131102649744631756086217039436105506718259555202693105704531475342998173713977021320173385536695783610743095004955 + (440729483705729139824116157487935517300783488322657268687593525829817483954219377134106703277258920119754361724850604841 : Int) * 1) * (124762523131102649744631756086217039436105506718259555202693105704531475342998173713977021320173385536695783610743095004955 : Int) = (125203252614808378884455872243704974953406290206582212471380699230361292826952393091111128023450644456815537972467945609796 : Int) * 1 * 124762523131102649744631756086217039436105506718259555202693105704531475342998173713977021320173385536695783610743095004955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G030082F00LogY ^ 2) * q11EdgeS004G030082F00LogH1)) = N3.frac (125203252614808378884455872243704974953406290206582212471380699230361292826952393091111128023450644456815537972467945609796) (124762523131102649744631756086217039436105506718259555202693105704531475342998173713977021320173385536695783610743095004955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (124762523131102649744631756086217039436105506718259555202693105704531475342998173713977021320173385536695783610743095004955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (124762523131102649744631756086217039436105506718259555202693105704531475342998173713977021320173385536695783610743095004955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (125203252614808378884455872243704974953406290206582212471380699230361292826952393091111128023450644456815537972467945609796 : Int) * 124762523131102649744631756086217039436105506718259555202693105704531475342998173713977021320173385536695783610743095004955 = (125203252614808378884455872243704974953406290206582212471380699230361292826952393091111128023450644456815537972467945609796 : Int) * 124762523131102649744631756086217039436105506718259555202693105704531475342998173713977021320173385536695783610743095004955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G030082F00LogY ^ 2) * q11EdgeS004G030082F00LogH1)) = q11EdgeS004G030082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082F00LogY ^ 2) 0 5 q11EdgeS004G030082F00LogH1 q11EdgeS004G030082F00LogH0 q11EdgeS004G030082F00LogH1_exact hBridge32
theorem q11EdgeS004G030082F00LogP0_exact : (q11EdgeS004G030082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G030082F00LogP0 := by
  have hBridge1 : q11EdgeS004G030082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G030082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G030082F00LogP1_exact : (q11EdgeS004G030082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G030082F00LogP1 := by
  have hBridge1 : q11EdgeS004G030082F00LogP1 = N3.frac (10471335370384189914001) (994372110200204015139729) := rfl
  have hBridge2 : q11EdgeS004G030082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G030082F00LogY = N3.frac (-102329542999) (997182084777) := rfl
  have hInt4 : (997182084777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (997182084777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (994372110200204015139729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102329542999 : Int) * (-102329542999 : Int) * (994372110200204015139729 : Int) = (10471335370384189914001 : Int) * 997182084777 * 997182084777 := rfl
  have hBridge8 : (q11EdgeS004G030082F00LogY * q11EdgeS004G030082F00LogY) = N3.frac (10471335370384189914001) (994372110200204015139729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082F00LogY ^ 2) = (q11EdgeS004G030082F00LogY * q11EdgeS004G030082F00LogY) := pow_two q11EdgeS004G030082F00LogY
  have hBridge10 : (q11EdgeS004G030082F00LogY ^ 2) = N3.frac (10471335370384189914001) (994372110200204015139729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (994372110200204015139729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (994372110200204015139729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10471335370384189914001 : Int) * (994372110200204015139729 : Int) = (10471335370384189914001 : Int) * 1 * 994372110200204015139729 := rfl
  have hBridge15 : (q11EdgeS004G030082F00LogP0 * (q11EdgeS004G030082F00LogY ^ 2)) = N3.frac (10471335370384189914001) (994372110200204015139729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (994372110200204015139729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (994372110200204015139729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10471335370384189914001 : Int) * 994372110200204015139729 = (10471335370384189914001 : Int) * 994372110200204015139729 := rfl
  have hBridge19 : (q11EdgeS004G030082F00LogP0 * (q11EdgeS004G030082F00LogY ^ 2)) = q11EdgeS004G030082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082F00LogY ^ 2) 0 q11EdgeS004G030082F00LogP0 q11EdgeS004G030082F00LogP1 q11EdgeS004G030082F00LogP0_exact hBridge19
theorem q11EdgeS004G030082F00LogP2_exact : (q11EdgeS004G030082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G030082F00LogP2 := by
  have hBridge1 : q11EdgeS004G030082F00LogP2 = N3.frac (109648864439058999770699460920760095775828001) (988775893544006677970010188794448838643394193441) := rfl
  have hBridge2 : q11EdgeS004G030082F00LogP1 = N3.frac (10471335370384189914001) (994372110200204015139729) := rfl
  have hBridge3 : q11EdgeS004G030082F00LogY = N3.frac (-102329542999) (997182084777) := rfl
  have hInt4 : (997182084777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (997182084777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (994372110200204015139729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102329542999 : Int) * (-102329542999 : Int) * (994372110200204015139729 : Int) = (10471335370384189914001 : Int) * 997182084777 * 997182084777 := rfl
  have hBridge8 : (q11EdgeS004G030082F00LogY * q11EdgeS004G030082F00LogY) = N3.frac (10471335370384189914001) (994372110200204015139729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082F00LogY ^ 2) = (q11EdgeS004G030082F00LogY * q11EdgeS004G030082F00LogY) := pow_two q11EdgeS004G030082F00LogY
  have hBridge10 : (q11EdgeS004G030082F00LogY ^ 2) = N3.frac (10471335370384189914001) (994372110200204015139729) := hBridge9.trans hBridge8
  have hInt11 : (994372110200204015139729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (994372110200204015139729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (988775893544006677970010188794448838643394193441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10471335370384189914001 : Int) * (10471335370384189914001 : Int) * (988775893544006677970010188794448838643394193441 : Int) = (109648864439058999770699460920760095775828001 : Int) * 994372110200204015139729 * 994372110200204015139729 := rfl
  have hBridge15 : (q11EdgeS004G030082F00LogP1 * (q11EdgeS004G030082F00LogY ^ 2)) = N3.frac (109648864439058999770699460920760095775828001) (988775893544006677970010188794448838643394193441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (988775893544006677970010188794448838643394193441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (988775893544006677970010188794448838643394193441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (109648864439058999770699460920760095775828001 : Int) * 988775893544006677970010188794448838643394193441 = (109648864439058999770699460920760095775828001 : Int) * 988775893544006677970010188794448838643394193441 := rfl
  have hBridge19 : (q11EdgeS004G030082F00LogP1 * (q11EdgeS004G030082F00LogY ^ 2)) = q11EdgeS004G030082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082F00LogY ^ 2) 1 q11EdgeS004G030082F00LogP1 q11EdgeS004G030082F00LogP2 q11EdgeS004G030082F00LogP1_exact hBridge19
theorem q11EdgeS004G030082F00LogP3_exact : (q11EdgeS004G030082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G030082F00LogP3 := by
  have hBridge1 : q11EdgeS004G030082F00LogP3 = N3.frac (1148170032523179701614896539006758062792779219379363253078757742001) (983211171778446202188012931098453046462509642572229543039377692870317489) := rfl
  have hBridge2 : q11EdgeS004G030082F00LogP2 = N3.frac (109648864439058999770699460920760095775828001) (988775893544006677970010188794448838643394193441) := rfl
  have hBridge3 : q11EdgeS004G030082F00LogY = N3.frac (-102329542999) (997182084777) := rfl
  have hInt4 : (997182084777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (997182084777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (994372110200204015139729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102329542999 : Int) * (-102329542999 : Int) * (994372110200204015139729 : Int) = (10471335370384189914001 : Int) * 997182084777 * 997182084777 := rfl
  have hBridge8 : (q11EdgeS004G030082F00LogY * q11EdgeS004G030082F00LogY) = N3.frac (10471335370384189914001) (994372110200204015139729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082F00LogY ^ 2) = (q11EdgeS004G030082F00LogY * q11EdgeS004G030082F00LogY) := pow_two q11EdgeS004G030082F00LogY
  have hBridge10 : (q11EdgeS004G030082F00LogY ^ 2) = N3.frac (10471335370384189914001) (994372110200204015139729) := hBridge9.trans hBridge8
  have hInt11 : (988775893544006677970010188794448838643394193441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (994372110200204015139729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (983211171778446202188012931098453046462509642572229543039377692870317489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (109648864439058999770699460920760095775828001 : Int) * (10471335370384189914001 : Int) * (983211171778446202188012931098453046462509642572229543039377692870317489 : Int) = (1148170032523179701614896539006758062792779219379363253078757742001 : Int) * 988775893544006677970010188794448838643394193441 * 994372110200204015139729 := rfl
  have hBridge15 : (q11EdgeS004G030082F00LogP2 * (q11EdgeS004G030082F00LogY ^ 2)) = N3.frac (1148170032523179701614896539006758062792779219379363253078757742001) (983211171778446202188012931098453046462509642572229543039377692870317489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (983211171778446202188012931098453046462509642572229543039377692870317489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (983211171778446202188012931098453046462509642572229543039377692870317489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1148170032523179701614896539006758062792779219379363253078757742001 : Int) * 983211171778446202188012931098453046462509642572229543039377692870317489 = (1148170032523179701614896539006758062792779219379363253078757742001 : Int) * 983211171778446202188012931098453046462509642572229543039377692870317489 := rfl
  have hBridge19 : (q11EdgeS004G030082F00LogP2 * (q11EdgeS004G030082F00LogY ^ 2)) = q11EdgeS004G030082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082F00LogY ^ 2) 2 q11EdgeS004G030082F00LogP2 q11EdgeS004G030082F00LogP3 q11EdgeS004G030082F00LogP2_exact hBridge19
theorem q11EdgeS004G030082F00LogP4_exact : (q11EdgeS004G030082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G030082F00LogP4 := by
  have hBridge1 : q11EdgeS004G030082F00LogP4 = N3.frac (12022873472775137300439718030394546314096228942590287086218994820270873410749277135656001) (977677767653748826911463768964625856610211268220125441264737101411463336940255431269594927420481) := rfl
  have hBridge2 : q11EdgeS004G030082F00LogP3 = N3.frac (1148170032523179701614896539006758062792779219379363253078757742001) (983211171778446202188012931098453046462509642572229543039377692870317489) := rfl
  have hBridge3 : q11EdgeS004G030082F00LogY = N3.frac (-102329542999) (997182084777) := rfl
  have hInt4 : (997182084777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (997182084777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (994372110200204015139729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102329542999 : Int) * (-102329542999 : Int) * (994372110200204015139729 : Int) = (10471335370384189914001 : Int) * 997182084777 * 997182084777 := rfl
  have hBridge8 : (q11EdgeS004G030082F00LogY * q11EdgeS004G030082F00LogY) = N3.frac (10471335370384189914001) (994372110200204015139729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082F00LogY ^ 2) = (q11EdgeS004G030082F00LogY * q11EdgeS004G030082F00LogY) := pow_two q11EdgeS004G030082F00LogY
  have hBridge10 : (q11EdgeS004G030082F00LogY ^ 2) = N3.frac (10471335370384189914001) (994372110200204015139729) := hBridge9.trans hBridge8
  have hInt11 : (983211171778446202188012931098453046462509642572229543039377692870317489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (994372110200204015139729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (977677767653748826911463768964625856610211268220125441264737101411463336940255431269594927420481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1148170032523179701614896539006758062792779219379363253078757742001 : Int) * (10471335370384189914001 : Int) * (977677767653748826911463768964625856610211268220125441264737101411463336940255431269594927420481 : Int) = (12022873472775137300439718030394546314096228942590287086218994820270873410749277135656001 : Int) * 983211171778446202188012931098453046462509642572229543039377692870317489 * 994372110200204015139729 := rfl
  have hBridge15 : (q11EdgeS004G030082F00LogP3 * (q11EdgeS004G030082F00LogY ^ 2)) = N3.frac (12022873472775137300439718030394546314096228942590287086218994820270873410749277135656001) (977677767653748826911463768964625856610211268220125441264737101411463336940255431269594927420481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (977677767653748826911463768964625856610211268220125441264737101411463336940255431269594927420481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (977677767653748826911463768964625856610211268220125441264737101411463336940255431269594927420481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12022873472775137300439718030394546314096228942590287086218994820270873410749277135656001 : Int) * 977677767653748826911463768964625856610211268220125441264737101411463336940255431269594927420481 = (12022873472775137300439718030394546314096228942590287086218994820270873410749277135656001 : Int) * 977677767653748826911463768964625856610211268220125441264737101411463336940255431269594927420481 := rfl
  have hBridge19 : (q11EdgeS004G030082F00LogP3 * (q11EdgeS004G030082F00LogY ^ 2)) = q11EdgeS004G030082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082F00LogY ^ 2) 3 q11EdgeS004G030082F00LogP3 q11EdgeS004G030082F00LogP4 q11EdgeS004G030082F00LogP3_exact hBridge19
theorem q11EdgeS004G030082F00LogP5_exact : (q11EdgeS004G030082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G030082F00LogP5 := by
  have hBridge1 : q11EdgeS004G030082F00LogP5 = N3.frac (125895540249124093996251120178764050443480941562675414315871369589181566219023975179727893755775964634909570001) (972175504917682985023104592879613294307315636765658871709296927567777729945440314654366399897454952233993119044751389649) := rfl
  have hBridge2 : q11EdgeS004G030082F00LogP4 = N3.frac (12022873472775137300439718030394546314096228942590287086218994820270873410749277135656001) (977677767653748826911463768964625856610211268220125441264737101411463336940255431269594927420481) := rfl
  have hBridge3 : q11EdgeS004G030082F00LogY = N3.frac (-102329542999) (997182084777) := rfl
  have hInt4 : (997182084777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (997182084777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (994372110200204015139729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102329542999 : Int) * (-102329542999 : Int) * (994372110200204015139729 : Int) = (10471335370384189914001 : Int) * 997182084777 * 997182084777 := rfl
  have hBridge8 : (q11EdgeS004G030082F00LogY * q11EdgeS004G030082F00LogY) = N3.frac (10471335370384189914001) (994372110200204015139729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082F00LogY ^ 2) = (q11EdgeS004G030082F00LogY * q11EdgeS004G030082F00LogY) := pow_two q11EdgeS004G030082F00LogY
  have hBridge10 : (q11EdgeS004G030082F00LogY ^ 2) = N3.frac (10471335370384189914001) (994372110200204015139729) := hBridge9.trans hBridge8
  have hInt11 : (977677767653748826911463768964625856610211268220125441264737101411463336940255431269594927420481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (994372110200204015139729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (972175504917682985023104592879613294307315636765658871709296927567777729945440314654366399897454952233993119044751389649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12022873472775137300439718030394546314096228942590287086218994820270873410749277135656001 : Int) * (10471335370384189914001 : Int) * (972175504917682985023104592879613294307315636765658871709296927567777729945440314654366399897454952233993119044751389649 : Int) = (125895540249124093996251120178764050443480941562675414315871369589181566219023975179727893755775964634909570001 : Int) * 977677767653748826911463768964625856610211268220125441264737101411463336940255431269594927420481 * 994372110200204015139729 := rfl
  have hBridge15 : (q11EdgeS004G030082F00LogP4 * (q11EdgeS004G030082F00LogY ^ 2)) = N3.frac (125895540249124093996251120178764050443480941562675414315871369589181566219023975179727893755775964634909570001) (972175504917682985023104592879613294307315636765658871709296927567777729945440314654366399897454952233993119044751389649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (972175504917682985023104592879613294307315636765658871709296927567777729945440314654366399897454952233993119044751389649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (972175504917682985023104592879613294307315636765658871709296927567777729945440314654366399897454952233993119044751389649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (125895540249124093996251120178764050443480941562675414315871369589181566219023975179727893755775964634909570001 : Int) * 972175504917682985023104592879613294307315636765658871709296927567777729945440314654366399897454952233993119044751389649 = (125895540249124093996251120178764050443480941562675414315871369589181566219023975179727893755775964634909570001 : Int) * 972175504917682985023104592879613294307315636765658871709296927567777729945440314654366399897454952233993119044751389649 := rfl
  have hBridge19 : (q11EdgeS004G030082F00LogP4 * (q11EdgeS004G030082F00LogY ^ 2)) = q11EdgeS004G030082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082F00LogY ^ 2) 4 q11EdgeS004G030082F00LogP4 q11EdgeS004G030082F00LogP5 q11EdgeS004G030082F00LogP4_exact hBridge19
theorem q11EdgeS004G030082F00LogP6_exact : (q11EdgeS004G030082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G030082F00LogP6 := by
  have hBridge1 : q11EdgeS004G030082F00LogP6 = N3.frac (1318294423584279533763569421918009482571165445592497506605234998727030969433108670803148108614915818298010149853070960431096079484001) (966704208309945245633536401997845380518148812992838508154826319328288215548159307116707134143349984749770983920160748686544106805563307659265121) := rfl
  have hBridge2 : q11EdgeS004G030082F00LogP5 = N3.frac (125895540249124093996251120178764050443480941562675414315871369589181566219023975179727893755775964634909570001) (972175504917682985023104592879613294307315636765658871709296927567777729945440314654366399897454952233993119044751389649) := rfl
  have hBridge3 : q11EdgeS004G030082F00LogY = N3.frac (-102329542999) (997182084777) := rfl
  have hInt4 : (997182084777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (997182084777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (994372110200204015139729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102329542999 : Int) * (-102329542999 : Int) * (994372110200204015139729 : Int) = (10471335370384189914001 : Int) * 997182084777 * 997182084777 := rfl
  have hBridge8 : (q11EdgeS004G030082F00LogY * q11EdgeS004G030082F00LogY) = N3.frac (10471335370384189914001) (994372110200204015139729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082F00LogY ^ 2) = (q11EdgeS004G030082F00LogY * q11EdgeS004G030082F00LogY) := pow_two q11EdgeS004G030082F00LogY
  have hBridge10 : (q11EdgeS004G030082F00LogY ^ 2) = N3.frac (10471335370384189914001) (994372110200204015139729) := hBridge9.trans hBridge8
  have hInt11 : (972175504917682985023104592879613294307315636765658871709296927567777729945440314654366399897454952233993119044751389649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (994372110200204015139729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (966704208309945245633536401997845380518148812992838508154826319328288215548159307116707134143349984749770983920160748686544106805563307659265121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (125895540249124093996251120178764050443480941562675414315871369589181566219023975179727893755775964634909570001 : Int) * (10471335370384189914001 : Int) * (966704208309945245633536401997845380518148812992838508154826319328288215548159307116707134143349984749770983920160748686544106805563307659265121 : Int) = (1318294423584279533763569421918009482571165445592497506605234998727030969433108670803148108614915818298010149853070960431096079484001 : Int) * 972175504917682985023104592879613294307315636765658871709296927567777729945440314654366399897454952233993119044751389649 * 994372110200204015139729 := rfl
  have hBridge15 : (q11EdgeS004G030082F00LogP5 * (q11EdgeS004G030082F00LogY ^ 2)) = N3.frac (1318294423584279533763569421918009482571165445592497506605234998727030969433108670803148108614915818298010149853070960431096079484001) (966704208309945245633536401997845380518148812992838508154826319328288215548159307116707134143349984749770983920160748686544106805563307659265121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (966704208309945245633536401997845380518148812992838508154826319328288215548159307116707134143349984749770983920160748686544106805563307659265121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (966704208309945245633536401997845380518148812992838508154826319328288215548159307116707134143349984749770983920160748686544106805563307659265121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1318294423584279533763569421918009482571165445592497506605234998727030969433108670803148108614915818298010149853070960431096079484001 : Int) * 966704208309945245633536401997845380518148812992838508154826319328288215548159307116707134143349984749770983920160748686544106805563307659265121 = (1318294423584279533763569421918009482571165445592497506605234998727030969433108670803148108614915818298010149853070960431096079484001 : Int) * 966704208309945245633536401997845380518148812992838508154826319328288215548159307116707134143349984749770983920160748686544106805563307659265121 := rfl
  have hBridge19 : (q11EdgeS004G030082F00LogP5 * (q11EdgeS004G030082F00LogY ^ 2)) = q11EdgeS004G030082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082F00LogY ^ 2) 5 q11EdgeS004G030082F00LogP5 q11EdgeS004G030082F00LogP6 q11EdgeS004G030082F00LogP5_exact hBridge19
def q11EdgeS004G030082F00LogPositive : QI := ⟨((257489007287 : Rat) / 137438953472), ((2059912058299 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G030082F00LogPositive_exact : logPos q11EdgeS004G030082F00LogArgument q11EdgeS004G030082F00LogK = q11EdgeS004G030082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G030082F00LogArgument q11EdgeS004G030082F00LogK q11EdgeS004G030082F00LogDown q11EdgeS004G030082F00LogUp q11EdgeS004G030082F00LogY q11EdgeS004G030082F00LogH0 q11EdgeS004G030082F00LogP6 q11EdgeS004G030082F00LogPositive
    q11EdgeS004G030082F00LogDown_exact q11EdgeS004G030082F00LogUp_exact q11EdgeS004G030082F00LogY_exact q11EdgeS004G030082F00LogH0_exact q11EdgeS004G030082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082F00LogDown = N3.frac (447426270889) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G030082F00LogUp = N3.frac (894852541779) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G030082F00LogY = N3.frac (-102329542999) (997182084777) := rfl
  have hBridge7 : q11EdgeS004G030082F00LogH0 = N3.frac (125203252614808378884455872243704974953406290206582212471380699230361292826952393091111128023450644456815537972467945609796) (124762523131102649744631756086217039436105506718259555202693105704531475342998173713977021320173385536695783610743095004955) := rfl
  have hBridge8 : q11EdgeS004G030082F00LogP6 = N3.frac (1318294423584279533763569421918009482571165445592497506605234998727030969433108670803148108614915818298010149853070960431096079484001) (966704208309945245633536401997845380518148812992838508154826319328288215548159307116707134143349984749770983920160748686544106805563307659265121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (447426270889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 447426270888 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G030082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (997182084777 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 997182084776 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-102329542999 : Int) * 1 < (0 : Int) * 997182084777 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102329542998 rfl
  have hBridge16 : q11EdgeS004G030082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G030082F00LogY) = N3.frac (102329542999) (997182084777) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-102329542999) (997182084777))
  have hInt18 : (997182084777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (124762523131102649744631756086217039436105506718259555202693105704531475342998173713977021320173385536695783610743095004955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (124410952917911625963140721198212465540196513675044042830022227951369527958546490013807207023923073396592480536986468131198402045070035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-102329542999 : Int) * (125203252614808378884455872243704974953406290206582212471380699230361292826952393091111128023450644456815537972467945609796 : Int) * (124410952917911625963140721198212465540196513675044042830022227951369527958546490013807207023923073396592480536986468131198402045070035 : Int) = (-12811991622061693191202410831480258841564806995211527103918705318791942120640855174942806699763086602297966591564975918426813057618204 : Int) * 997182084777 * 124762523131102649744631756086217039436105506718259555202693105704531475342998173713977021320173385536695783610743095004955 := rfl
  have hBridge22 : (q11EdgeS004G030082F00LogY * q11EdgeS004G030082F00LogH0) = N3.frac (-12811991622061693191202410831480258841564806995211527103918705318791942120640855174942806699763086602297966591564975918426813057618204) (124410952917911625963140721198212465540196513675044042830022227951369527958546490013807207023923073396592480536986468131198402045070035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (124410952917911625963140721198212465540196513675044042830022227951369527958546490013807207023923073396592480536986468131198402045070035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (124410952917911625963140721198212465540196513675044042830022227951369527958546490013807207023923073396592480536986468131198402045070035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-12811991622061693191202410831480258841564806995211527103918705318791942120640855174942806699763086602297966591564975918426813057618204 : Int) * (124410952917911625963140721198212465540196513675044042830022227951369527958546490013807207023923073396592480536986468131198402045070035 : Int) = (-25623983244123386382404821662960517683129613990423054207837410637583884241281710349885613399526173204595933183129951836853626115236408 : Int) * 1 * 124410952917911625963140721198212465540196513675044042830022227951369527958546490013807207023923073396592480536986468131198402045070035 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G030082F00LogY * q11EdgeS004G030082F00LogH0)) = N3.frac (-25623983244123386382404821662960517683129613990423054207837410637583884241281710349885613399526173204595933183129951836853626115236408) (124410952917911625963140721198212465540196513675044042830022227951369527958546490013807207023923073396592480536986468131198402045070035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (997182084777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (966704208309945245633536401997845380518148812992838508154826319328288215548159307116707134143349984749770983920160748686544106805563307659265121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (963980117805210487823569185491331004407186493824926608332716224602131973051034643715553832872414735763527786418808439496213216911734972913521845318541163017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (102329542999 : Int) * (1318294423584279533763569421918009482571165445592497506605234998727030969433108670803148108614915818298010149853070960431096079484001 : Int) * (963980117805210487823569185491331004407186493824926608332716224602131973051034643715553832872414735763527786418808439496213216911734972913521845318541163017 : Int) = (134900465903509452250694849459880524399255815542300468633960681320737425850209948383190480245075550561291500625528258377632073842258402062058999 : Int) * 997182084777 * 966704208309945245633536401997845380518148812992838508154826319328288215548159307116707134143349984749770983920160748686544106805563307659265121 := rfl
  have hBridge32 : ((-q11EdgeS004G030082F00LogY) * q11EdgeS004G030082F00LogP6) = N3.frac (134900465903509452250694849459880524399255815542300468633960681320737425850209948383190480245075550561291500625528258377632073842258402062058999) (963980117805210487823569185491331004407186493824926608332716224602131973051034643715553832872414735763527786418808439496213216911734972913521845318541163017) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (997182084777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (997182084777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (994372110200204015139729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-102329542999 : Int) * (-102329542999 : Int) * (994372110200204015139729 : Int) = (10471335370384189914001 : Int) * 997182084777 * 997182084777 := rfl
  have hBridge37 : (q11EdgeS004G030082F00LogY * q11EdgeS004G030082F00LogY) = N3.frac (10471335370384189914001) (994372110200204015139729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G030082F00LogY ^ 2) = (q11EdgeS004G030082F00LogY * q11EdgeS004G030082F00LogY) := pow_two q11EdgeS004G030082F00LogY
  have hBridge39 : (q11EdgeS004G030082F00LogY ^ 2) = N3.frac (10471335370384189914001) (994372110200204015139729) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (994372110200204015139729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (994372110200204015139729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 994372110200204015139729 - (10471335370384189914001 : Int) * 1) * (994372110200204015139729 : Int) = (983900774829819825225728 : Int) * 1 * 994372110200204015139729 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G030082F00LogY ^ 2)) = N3.frac (983900774829819825225728) (994372110200204015139729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (963980117805210487823569185491331004407186493824926608332716224602131973051034643715553832872414735763527786418808439496213216911734972913521845318541163017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (994372110200204015139729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (953828828362982980170704037352930110248804922849287712385251846591419256335683317751703205835828633601559267813814729316855733337867066163734297038494367744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (983900774829819825225728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (134900465903509452250694849459880524399255815542300468633960681320737425850209948383190480245075550561291500625528258377632073842258402062058999 : Int) * 994372110200204015139729 * (953828828362982980170704037352930110248804922849287712385251846591419256335683317751703205835828633601559267813814729316855733337867066163734297038494367744 : Int) = (134900465903509452250694849459880524399255815542300468633960681320737425850209948383190480245075550561291500625528258377632073842258402062058999 : Int) * 963980117805210487823569185491331004407186493824926608332716224602131973051034643715553832872414735763527786418808439496213216911734972913521845318541163017 * (983900774829819825225728 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G030082F00LogY) * q11EdgeS004G030082F00LogP6) / ((1 : Rat) - (q11EdgeS004G030082F00LogY ^ 2))) = N3.frac (134900465903509452250694849459880524399255815542300468633960681320737425850209948383190480245075550561291500625528258377632073842258402062058999) (953828828362982980170704037352930110248804922849287712385251846591419256335683317751703205835828633601559267813814729316855733337867066163734297038494367744) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (953828828362982980170704037352930110248804922849287712385251846591419256335683317751703205835828633601559267813814729316855733337867066163734297038494367744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (476914414181491490085352018676465055124402461424643856192625923295709628167841658875851602917914316800779633906907364658427866668933533081867148519247183872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (134900465903509452250694849459880524399255815542300468633960681320737425850209948383190480245075550561291500625528258377632073842258402062058999 : Int) * (476914414181491490085352018676465055124402461424643856192625923295709628167841658875851602917914316800779633906907364658427866668933533081867148519247183872 : Int) = (134900465903509452250694849459880524399255815542300468633960681320737425850209948383190480245075550561291500625528258377632073842258402062058999 : Int) * 1 * 953828828362982980170704037352930110248804922849287712385251846591419256335683317751703205835828633601559267813814729316855733337867066163734297038494367744 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G030082F00LogY) * q11EdgeS004G030082F00LogP6) / ((1 : Rat) - (q11EdgeS004G030082F00LogY ^ 2)))) = N3.frac (134900465903509452250694849459880524399255815542300468633960681320737425850209948383190480245075550561291500625528258377632073842258402062058999) (476914414181491490085352018676465055124402461424643856192625923295709628167841658875851602917914316800779633906907364658427866668933533081867148519247183872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS004G030082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS004G030082F00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G030082F00LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G030082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((894852541779 : Int) * 549755813888 - (447426270889 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G030082F00LogUp - q11EdgeS004G030082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (894852541778 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (447426270889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (894852541778 : Int) = (1 : Int) * 1099511627776 * (447426270889 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G030082F00LogUp - q11EdgeS004G030082F00LogDown) / q11EdgeS004G030082F00LogDown) = N3.frac (1) (894852541778) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (124410952917911625963140721198212465540196513675044042830022227951369527958546490013807207023923073396592480536986468131198402045070035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (476914414181491490085352018676465055124402461424643856192625923295709628167841658875851602917914316800779633906907364658427866668933533081867148519247183872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (183612049459874223682860527190439046222894947648487884634160980468848206844619038667202867123397011968300159054159335393494728667539410236518852179910165790720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-25623983244123386382404821662960517683129613990423054207837410637583884241281710349885613399526173204595933183129951836853626115236408 : Int) * 476914414181491490085352018676465055124402461424643856192625923295709628167841658875851602917914316800779633906907364658427866668933533081867148519247183872 - (134900465903509452250694849459880524399255815542300468633960681320737425850209948383190480245075550561291500625528258377632073842258402062058999 : Int) * 124410952917911625963140721198212465540196513675044042830022227951369527958546490013807207023923073396592480536986468131198402045070035) * (183612049459874223682860527190439046222894947648487884634160980468848206844619038667202867123397011968300159054159335393494728667539410236518852179910165790720 : Int) = (-37817185452230916844934774046370802166112296948232581126928401507451054010633280665378502103403597501391518420675458002330765655323754397384259338686918572151 : Int) * 124410952917911625963140721198212465540196513675044042830022227951369527958546490013807207023923073396592480536986468131198402045070035 * 476914414181491490085352018676465055124402461424643856192625923295709628167841658875851602917914316800779633906907364658427866668933533081867148519247183872 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G030082F00LogY * q11EdgeS004G030082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G030082F00LogY) * q11EdgeS004G030082F00LogP6) / ((1 : Rat) - (q11EdgeS004G030082F00LogY ^ 2))))) = N3.frac (-37817185452230916844934774046370802166112296948232581126928401507451054010633280665378502103403597501391518420675458002330765655323754397384259338686918572151) (183612049459874223682860527190439046222894947648487884634160980468848206844619038667202867123397011968300159054159335393494728667539410236518852179910165790720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G030082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (183612049459874223682860527190439046222894947648487884634160980468848206844619038667202867123397011968300159054159335393494728667539410236518852179910165790720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (17510609575259611480985691756290344831742758526657856429496858641514607128583816401214873039569569775419250398078855075215790621522847198154339998236672000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-37817185452230916844934774046370802166112296948232581126928401507451054010633280665378502103403597501391518420675458002330765655323754397384259338686918572151 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 183612049459874223682860527190439046222894947648487884634160980468848206844619038667202867123397011968300159054159335393494728667539410236518852179910165790720) * (17510609575259611480985691756290344831742758526657856429496858641514607128583816401214873039569569775419250398078855075215790621522847198154339998236672000000000000000000000 : Int) = (32805761122475073299308160012982717792479892398093249721491750685458545057967355971118626589210171247609064604312880331519041849153041907658168072140271296678501387943786297 : Int) * 183612049459874223682860527190439046222894947648487884634160980468848206844619038667202867123397011968300159054159335393494728667539410236518852179910165790720 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G030082F00LogY * q11EdgeS004G030082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G030082F00LogY) * q11EdgeS004G030082F00LogP6) / ((1 : Rat) - (q11EdgeS004G030082F00LogY ^ 2))))) + ((q11EdgeS004G030082F00LogK : Rat) * L2.lo)) = N3.frac (32805761122475073299308160012982717792479892398093249721491750685458545057967355971118626589210171247609064604312880331519041849153041907658168072140271296678501387943786297) (17510609575259611480985691756290344831742758526657856429496858641514607128583816401214873039569569775419250398078855075215790621522847198154339998236672000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (124410952917911625963140721198212465540196513675044042830022227951369527958546490013807207023923073396592480536986468131198402045070035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (476914414181491490085352018676465055124402461424643856192625923295709628167841658875851602917914316800779633906907364658427866668933533081867148519247183872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (183612049459874223682860527190439046222894947648487884634160980468848206844619038667202867123397011968300159054159335393494728667539410236518852179910165790720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-25623983244123386382404821662960517683129613990423054207837410637583884241281710349885613399526173204595933183129951836853626115236408 : Int) * 476914414181491490085352018676465055124402461424643856192625923295709628167841658875851602917914316800779633906907364658427866668933533081867148519247183872 + (134900465903509452250694849459880524399255815542300468633960681320737425850209948383190480245075550561291500625528258377632073842258402062058999 : Int) * 124410952917911625963140721198212465540196513675044042830022227951369527958546490013807207023923073396592480536986468131198402045070035) * (183612049459874223682860527190439046222894947648487884634160980468848206844619038667202867123397011968300159054159335393494728667539410236518852179910165790720 : Int) = (-37817185452127043486189071768137767132028188944445154148960830146602904286016312847473840443148540831602810246743263546849108896372977700525720369099133142921 : Int) * 124410952917911625963140721198212465540196513675044042830022227951369527958546490013807207023923073396592480536986468131198402045070035 * 476914414181491490085352018676465055124402461424643856192625923295709628167841658875851602917914316800779633906907364658427866668933533081867148519247183872 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G030082F00LogY * q11EdgeS004G030082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G030082F00LogY) * q11EdgeS004G030082F00LogP6) / ((1 : Rat) - (q11EdgeS004G030082F00LogY ^ 2))))) = N3.frac (-37817185452127043486189071768137767132028188944445154148960830146602904286016312847473840443148540831602810246743263546849108896372977700525720369099133142921) (183612049459874223682860527190439046222894947648487884634160980468848206844619038667202867123397011968300159054159335393494728667539410236518852179910165790720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (183612049459874223682860527190439046222894947648487884634160980468848206844619038667202867123397011968300159054159335393494728667539410236518852179910165790720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (894852541778 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (183612049459874223682860527190439046222894947648487884634160980468848206844619038667202867123397011968300159054159335393494728667539410236518852179910165790720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-37817185452127043486189071768137767132028188944445154148960830146602904286016312847473840443148540831602810246743263546849108896372977700525720369099133142921 : Int) * 894852541778 + (1 : Int) * 183612049459874223682860527190439046222894947648487884634160980468848206844619038667202867123397011968300159054159335393494728667539410236518852179910165790720) * (183612049459874223682860527190439046222894947648487884634160980468848206844619038667202867123397011968300159054159335393494728667539410236518852179910165790720 : Int) = (-37817185451921856552155167304983895554815193178753760485096178267442109883710704194292561152919462095237939428237725367618693511150049044882442806850976204681 : Int) * 183612049459874223682860527190439046222894947648487884634160980468848206844619038667202867123397011968300159054159335393494728667539410236518852179910165790720 * 894852541778 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G030082F00LogY * q11EdgeS004G030082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G030082F00LogY) * q11EdgeS004G030082F00LogP6) / ((1 : Rat) - (q11EdgeS004G030082F00LogY ^ 2))))) + ((q11EdgeS004G030082F00LogUp - q11EdgeS004G030082F00LogDown) / q11EdgeS004G030082F00LogDown)) = N3.frac (-37817185451921856552155167304983895554815193178753760485096178267442109883710704194292561152919462095237939428237725367618693511150049044882442806850976204681) (183612049459874223682860527190439046222894947648487884634160980468848206844619038667202867123397011968300159054159335393494728667539410236518852179910165790720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G030082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (183612049459874223682860527190439046222894947648487884634160980468848206844619038667202867123397011968300159054159335393494728667539410236518852179910165790720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (17510609575259611480985691756290344831742758526657856429496858641514607128583816401214873039569569775419250398078855075215790621522847198154339998236672000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-37817185451921856552155167304983895554815193178753760485096178267442109883710704194292561152919462095237939428237725367618693511150049044882442806850976204681 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 183612049459874223682860527190439046222894947648487884634160980468848206844619038667202867123397011968300159054159335393494728667539410236518852179910165790720) * (17510609575259611480985691756290344831742758526657856429496858641514607128583816401214873039569569775419250398078855075215790621522847198154339998236672000000000000000000000 : Int) = (32805761122504547585705182535886782856180156885459939191830658698130436058793720432301457931050723818157616887963080571713073814536207587464143100925839591030036856668965063 : Int) * 183612049459874223682860527190439046222894947648487884634160980468848206844619038667202867123397011968300159054159335393494728667539410236518852179910165790720 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G030082F00LogY * q11EdgeS004G030082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G030082F00LogY) * q11EdgeS004G030082F00LogP6) / ((1 : Rat) - (q11EdgeS004G030082F00LogY ^ 2))))) + ((q11EdgeS004G030082F00LogUp - q11EdgeS004G030082F00LogDown) / q11EdgeS004G030082F00LogDown)) + ((q11EdgeS004G030082F00LogK : Rat) * L2.hi)) = N3.frac (32805761122504547585705182535886782856180156885459939191830658698130436058793720432301457931050723818157616887963080571713073814536207587464143100925839591030036856668965063) (17510609575259611480985691756290344831742758526657856429496858641514607128583816401214873039569569775419250398078855075215790621522847198154339998236672000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (17510609575259611480985691756290344831742758526657856429496858641514607128583816401214873039569569775419250398078855075215790621522847198154339998236672000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2059912058296 : Int) * 17510609575259611480985691756290344831742758526657856429496858641514607128583816401214873039569569775419250398078855075215790621522847198154339998236672000000000000000000000 ≤ (32805761122475073299308160012982717792479892398093249721491750685458545057967355971118626589210171247609064604312880331519041849153041907658168072140271296678501387943786297 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12512136952720697888657905219172348936147776470921955215979884463444263093981886787919936663296817332768681208751066760024864890773579128037459544198371202347732999153385472 rfl
  have hInt115 : (32805761122475073299308160012982717792479892398093249721491750685458545057967355971118626589210171247609064604312880331519041849153041907658168072140271296678501387943786297 : Int) * 1099511627776 < ((2059912058296 : Int)+1) * 17510609575259611480985691756290344831742758526657856429496858641514607128583816401214873039569569775419250398078855075215790621522847198154339998236672000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4998472622538913592327786537117995895594982055735901213516974178070344034601929613294936376272752442650569189327788315190925730749268070116880454038300797652267000846614527 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G030082F00LogY * q11EdgeS004G030082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G030082F00LogY) * q11EdgeS004G030082F00LogP6) / ((1 : Rat) - (q11EdgeS004G030082F00LogY ^ 2))))) + ((q11EdgeS004G030082F00LogK : Rat) * L2.lo))) = N3.frac (2059912058296) 1099511627776 := root129_rdn_cert (2059912058296 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (17510609575259611480985691756290344831742758526657856429496858641514607128583816401214873039569569775419250398078855075215790621522847198154339998236672000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2059912058299 : Int)-1) * 17510609575259611480985691756290344831742758526657856429496858641514607128583816401214873039569569775419250398078855075215790621522847198154339998236672000000000000000000000 < (32805761122504547585705182535886782856180156885459939191830658698130436058793720432301457931050723818157616887963080571713073814536207587464143100925839591030036856668965063 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9898238416127723284669342583082595538937186750258261756186276499056798688186308997066443275297476418403917496679624948614263799093100482557431327397696785368177600404389887 rfl
  have hInt119 : (32805761122504547585705182535886782856180156885459939191830658698130436058793720432301457931050723818157616887963080571713073814536207587464143100925839591030036856668965063 : Int) * 1099511627776 ≤ (2059912058299 : Int) * 17510609575259611480985691756290344831742758526657856429496858641514607128583816401214873039569569775419250398078855075215790621522847198154339998236672000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7612371159131888196316349173207749292805571776399594673310582142457808440397507404148429764272093357015332901399230126601526822429746715596908670838975214631822399595610112 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G030082F00LogY * q11EdgeS004G030082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G030082F00LogY) * q11EdgeS004G030082F00LogP6) / ((1 : Rat) - (q11EdgeS004G030082F00LogY ^ 2))))) + ((q11EdgeS004G030082F00LogUp - q11EdgeS004G030082F00LogDown) / q11EdgeS004G030082F00LogDown)) + ((q11EdgeS004G030082F00LogK : Rat) * L2.hi))) = N3.frac (2059912058299) 1099511627776 := root129_rup_cert (2059912058299 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G030082F00LogPositive.lo = N3.frac (257489007287) (137438953472) := rfl
  have hBridge122 : q11EdgeS004G030082F00LogPositive.hi = N3.frac (2059912058299) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2059912058296 : Int) * 137438953472 = (257489007287 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G030082F00LogY * q11EdgeS004G030082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G030082F00LogY) * q11EdgeS004G030082F00LogP6) / ((1 : Rat) - (q11EdgeS004G030082F00LogY ^ 2))))) + ((q11EdgeS004G030082F00LogK : Rat) * L2.lo))) = q11EdgeS004G030082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2059912058299 : Int) * 1099511627776 = (2059912058299 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G030082F00LogY * q11EdgeS004G030082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G030082F00LogY) * q11EdgeS004G030082F00LogP6) / ((1 : Rat) - (q11EdgeS004G030082F00LogY ^ 2))))) + ((q11EdgeS004G030082F00LogUp - q11EdgeS004G030082F00LogDown) / q11EdgeS004G030082F00LogDown)) + ((q11EdgeS004G030082F00LogK : Rat) * L2.hi))) = q11EdgeS004G030082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G030082F00LogValue : QI := ⟨((257489007287 : Rat) / 137438953472), ((2059912058299 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G030082F00LogValue_exact : logI q11EdgeS004G030082F00LogArgument = q11EdgeS004G030082F00LogValue := by
  refine q11LogI082_exact q11EdgeS004G030082F00LogArgument q11EdgeS004G030082F00LogK q11EdgeS004G030082F00LogPositive q11EdgeS004G030082F00LogValue q11EdgeS004G030082F00LogK_exact q11EdgeS004G030082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082F00LogArgument = N3.frac (258908305838630896161715283992408934964610201) (39765307621447192390648531926018780025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (39765307621447192390648531926018780025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39765307621447192390648531926018780024999999 rfl
  have hInt7 : (0 : Int) * 39765307621447192390648531926018780025000000 < (258908305838630896161715283992408934964610201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 258908305838630896161715283992408934964610200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G030082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G030082F00LogPositive.lo = N3.frac (257489007287) (137438953472) := rfl
  have hBridge10 : q11EdgeS004G030082F00LogPositive.hi = N3.frac (2059912058299) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G030082F00LogValue.lo = N3.frac (257489007287) (137438953472) := rfl
  have hBridge12 : q11EdgeS004G030082F00LogValue.hi = N3.frac (2059912058299) (1099511627776) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (257489007287 : Int) * 137438953472 = (257489007287 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS004G030082F00LogPositive.lo = q11EdgeS004G030082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2059912058299 : Int) * 1099511627776 = (2059912058299 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G030082F00LogPositive.hi = q11EdgeS004G030082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G030082F00AtanMagnitude : Rat := ((14988829692241126606149 : Rat) / 5851776678550000000000)
def q11EdgeS004G030082F00AtanReduced : Rat := ((5851776678550000000000 : Rat) / 14988829692241126606149)
def q11EdgeS004G030082F00AtanRatio : Rat := ((-3285276335141126606149 : Rat) / 35829436063032253212298)
def q11EdgeS004G030082F00AtanDown : Rat := ((-3150516663 : Rat) / 34359738368)
def q11EdgeS004G030082F00AtanUp : Rat := ((-100816533215 : Rat) / 1099511627776)
def q11EdgeS004G030082F00AtanIndex : Nat := 2
theorem q11EdgeS004G030082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G030082F00AtanArgument = q11EdgeS004G030082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G030082F00AtanArgument = N3.frac (14988829692241126606149) (5851776678550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5851776678550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5851776678549999999999 rfl
  have hInt5 : (0 : Int) * 5851776678550000000000 ≤ (14988829692241126606149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14988829692241126606149 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G030082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G030082F00AtanMagnitude = N3.frac (14988829692241126606149) (5851776678550000000000) := rfl
  have hInt8 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14988829692241126606149 : Int) * 5851776678550000000000 = (14988829692241126606149 : Int) * 5851776678550000000000 := rfl
  have hBridge11 : q11EdgeS004G030082F00AtanArgument = q11EdgeS004G030082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G030082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G030082F00AtanMagnitude = q11EdgeS004G030082F00AtanReduced := by
  have hBridge1 : q11EdgeS004G030082F00AtanMagnitude = N3.frac (14988829692241126606149) (5851776678550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5851776678550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5851776678549999999999 rfl
  have hInt5 : (1 : Int) * 5851776678550000000000 < (14988829692241126606149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9137053013691126606148 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G030082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14988829692241126606149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14988829692241126606149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5851776678550000000000 * (14988829692241126606149 : Int) = (5851776678550000000000 : Int) * 1 * (14988829692241126606149 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G030082F00AtanMagnitude) = N3.frac (5851776678550000000000) (14988829692241126606149) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G030082F00AtanReduced = N3.frac (5851776678550000000000) (14988829692241126606149) := rfl
  have hInt14 : (14988829692241126606149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (14988829692241126606149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5851776678550000000000 : Int) * 14988829692241126606149 = (5851776678550000000000 : Int) * 14988829692241126606149 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G030082F00AtanMagnitude) = q11EdgeS004G030082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G030082F00AtanIndex_exact : atIdx q11EdgeS004G030082F00AtanReduced = q11EdgeS004G030082F00AtanIndex := by
  have hBridge1 : q11EdgeS004G030082F00AtanReduced = N3.frac (5851776678550000000000) (14988829692241126606149) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (14988829692241126606149 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14988829692241126606148 rfl
  have hInt12 : (1 : Int) * 14988829692241126606149 ≤ (5851776678550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31825383736158873393851 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G030082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (14988829692241126606149 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14988829692241126606148 rfl
  have hInt24 : (3 : Int) * 14988829692241126606149 ≤ (5851776678550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1847724351676620181553 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G030082F00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (14988829692241126606149 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14988829692241126606148 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (5851776678550000000000 : Int) * 8 < (5 : Int) * 14988829692241126606149 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28129935032805633030744 rfl
  have hBridge37 : q11EdgeS004G030082F00AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G030082F00AtanIndex]
theorem q11EdgeS004G030082F00AtanRatio_exact : (q11EdgeS004G030082F00AtanReduced - (q11EdgeS004G030082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G030082F00AtanReduced * ((q11EdgeS004G030082F00AtanIndex : Rat) / 4)) = q11EdgeS004G030082F00AtanRatio := by
  have hBridge1 : q11EdgeS004G030082F00AtanReduced = N3.frac (5851776678550000000000) (14988829692241126606149) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G030082F00AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G030082F00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G030082F00AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G030082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (14988829692241126606149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29977659384482253212298 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5851776678550000000000 : Int) * 2 - (1 : Int) * 14988829692241126606149) * (29977659384482253212298 : Int) = (-3285276335141126606149 : Int) * 14988829692241126606149 * 2 := rfl
  have hBridge16 : (q11EdgeS004G030082F00AtanReduced - ((q11EdgeS004G030082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-3285276335141126606149) (29977659384482253212298) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (14988829692241126606149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14988829692241126606149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5851776678550000000000 : Int) * (1 : Int) * (14988829692241126606149 : Int) = (2925888339275000000000 : Int) * 14988829692241126606149 * 2 := rfl
  have hBridge22 : (q11EdgeS004G030082F00AtanReduced * ((q11EdgeS004G030082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (2925888339275000000000) (14988829692241126606149) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (14988829692241126606149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14988829692241126606149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 14988829692241126606149 + (2925888339275000000000 : Int) * 1) * (14988829692241126606149 : Int) = (17914718031516126606149 : Int) * 1 * 14988829692241126606149 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G030082F00AtanReduced * ((q11EdgeS004G030082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (17914718031516126606149) (14988829692241126606149) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (29977659384482253212298 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (14988829692241126606149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35829436063032253212298 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17914718031516126606149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-3285276335141126606149 : Int) * 14988829692241126606149 * (35829436063032253212298 : Int) = (-3285276335141126606149 : Int) * 29977659384482253212298 * (17914718031516126606149 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G030082F00AtanReduced - ((q11EdgeS004G030082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G030082F00AtanReduced * ((q11EdgeS004G030082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-3285276335141126606149) (35829436063032253212298) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G030082F00AtanRatio = N3.frac (-3285276335141126606149) (35829436063032253212298) := rfl
  have hInt35 : (35829436063032253212298 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (35829436063032253212298 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-3285276335141126606149 : Int) * 35829436063032253212298 = (-3285276335141126606149 : Int) * 35829436063032253212298 := rfl
  have hBridge38 : ((q11EdgeS004G030082F00AtanReduced - ((q11EdgeS004G030082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G030082F00AtanReduced * ((q11EdgeS004G030082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G030082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G030082F00AtanDown_exact : rdn q11EdgeS004G030082F00AtanRatio = q11EdgeS004G030082F00AtanDown := by
  have hBridge1 : q11EdgeS004G030082F00AtanRatio = N3.frac (-3285276335141126606149) (35829436063032253212298) := rfl
  have hInt2 : 0 < (35829436063032253212298 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-100816533216 : Int) * 35829436063032253212298 ≤ (-3285276335141126606149 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14247600247574575895744 rfl
  have hInt4 : (-3285276335141126606149 : Int) * 1099511627776 < ((-100816533216 : Int)+1) * 35829436063032253212298 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21581835815457677316553 rfl
  have hBridge5 : (rdn q11EdgeS004G030082F00AtanRatio) = N3.frac (-100816533216) 1099511627776 := root129_rdn_cert (-100816533216 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G030082F00AtanDown = N3.frac (-3150516663) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-100816533216 : Int) * 34359738368 = (-3150516663 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G030082F00AtanRatio) = q11EdgeS004G030082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G030082F00AtanUp_exact : rup q11EdgeS004G030082F00AtanRatio = q11EdgeS004G030082F00AtanUp := by
  have hBridge1 : q11EdgeS004G030082F00AtanRatio = N3.frac (-3285276335141126606149) (35829436063032253212298) := rfl
  have hInt2 : 0 < (35829436063032253212298 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-100816533215 : Int)-1) * 35829436063032253212298 < (-3285276335141126606149 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14247600247574575895743 rfl
  have hInt4 : (-3285276335141126606149 : Int) * 1099511627776 ≤ (-100816533215 : Int) * 35829436063032253212298 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21581835815457677316554 rfl
  have hBridge5 : (rup q11EdgeS004G030082F00AtanRatio) = N3.frac (-100816533215) 1099511627776 := root129_rup_cert (-100816533215 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G030082F00AtanUp = N3.frac (-100816533215) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-100816533215 : Int) * 1099511627776 = (-100816533215 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G030082F00AtanRatio) = q11EdgeS004G030082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G030082F00AtanH0 : Rat := ((125790684824919475555221684976353255317607311560117751458986764104456651365392781442056213131194449671289259 : Rat) / (55 * 2 ^ 350))
def q11EdgeS004G030082F00AtanH1 : Rat := ((106311019935553915528430623382020512837972200018679597732347718501156534856861715929807 : Rat) / (165 * 2 ^ 280))
def q11EdgeS004G030082F00AtanH2 : Rat := ((17992556525900986414495237429971578984921767765572616628665076939 : Rat) / (55 * 2 ^ 210))
def q11EdgeS004G030082F00AtanH3 : Rat := ((15232195714176249584353448575395879931873895 : Rat) / (77 * 2 ^ 140))
def q11EdgeS004G030082F00AtanH4 : Rat := ((12897176030696958437543 : Rat) / (99 * 2 ^ 70))
def q11EdgeS004G030082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G030082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G030082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G030082F00AtanP1 : Rat := ((9925755243840655569 : Rat) / (1 * 2 ^ 70))
def q11EdgeS004G030082F00AtanP2 : Rat := ((98520617160630271892824498319690713761 : Rat) / (1 * 2 ^ 140))
def q11EdgeS004G030082F00AtanP3 : Rat := ((977891532408543599902119103892201877903737139803769585009 : Rat) / (1 * 2 ^ 210))
def q11EdgeS004G030082F00AtanP4 : Rat := ((9706312005711476017319739142705508776005733849033124622055186421017634765121 : Rat) / (1 * 2 ^ 280))
def q11EdgeS004G030082F00AtanP5 : Rat := ((96342477289044194266233071724271308102364097029630700934158161532759906355520492591909975608849 : Rat) / (1 * 2 ^ 350))
def q11EdgeS004G030082F00AtanP6 : Rat := ((956271849156329677761064474124207687148493924409984856384600776378706117587812742555779895774547444287540077530081 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS004G030082F00AtanH6_exact : hsum (-q11EdgeS004G030082F00AtanDown ^ 2) 6 0 = q11EdgeS004G030082F00AtanH6 := by
  have hBridge1 : q11EdgeS004G030082F00AtanDown = N3.frac (-3150516663) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3150516663 : Int) * (-3150516663 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (9925755243840655569 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G030082F00AtanDown * q11EdgeS004G030082F00AtanDown) = N3.frac (9925755243840655569) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F00AtanDown ^ 2) = (q11EdgeS004G030082F00AtanDown * q11EdgeS004G030082F00AtanDown) := pow_two q11EdgeS004G030082F00AtanDown
  have hBridge8 : (q11EdgeS004G030082F00AtanDown ^ 2) = N3.frac (9925755243840655569) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082F00AtanDown ^ 2)) = N3.frac (-9925755243840655569) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9925755243840655569) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G030082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G030082F00AtanH5_exact : hsum (-q11EdgeS004G030082F00AtanDown ^ 2) 5 1 = q11EdgeS004G030082F00AtanH5 := by
  have hBridge1 : q11EdgeS004G030082F00AtanDown = N3.frac (-3150516663) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3150516663 : Int) * (-3150516663 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (9925755243840655569 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G030082F00AtanDown * q11EdgeS004G030082F00AtanDown) = N3.frac (9925755243840655569) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F00AtanDown ^ 2) = (q11EdgeS004G030082F00AtanDown * q11EdgeS004G030082F00AtanDown) := pow_two q11EdgeS004G030082F00AtanDown
  have hBridge8 : (q11EdgeS004G030082F00AtanDown ^ 2) = N3.frac (9925755243840655569) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082F00AtanDown ^ 2)) = N3.frac (-9925755243840655569) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9925755243840655569) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9925755243840655569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G030082F00AtanDown ^ 2)) * q11EdgeS004G030082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G030082F00AtanDown ^ 2)) * q11EdgeS004G030082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G030082F00AtanDown ^ 2)) * q11EdgeS004G030082F00AtanH6)) = q11EdgeS004G030082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082F00AtanDown ^ 2) 5 0 q11EdgeS004G030082F00AtanH6 q11EdgeS004G030082F00AtanH5 q11EdgeS004G030082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7509a992c0e65aa7 : q11EdgeS004G030082F00AtanH4 = N3.frac (12897176030696958437543) (((99 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS004G030082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F00AtanH4_exact : hsum (-q11EdgeS004G030082F00AtanDown ^ 2) 4 2 = q11EdgeS004G030082F00AtanH4 := by
  have hBridge1 : q11EdgeS004G030082F00AtanDown = N3.frac (-3150516663) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3150516663 : Int) * (-3150516663 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (9925755243840655569 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G030082F00AtanDown * q11EdgeS004G030082F00AtanDown) = N3.frac (9925755243840655569) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F00AtanDown ^ 2) = (q11EdgeS004G030082F00AtanDown * q11EdgeS004G030082F00AtanDown) := pow_two q11EdgeS004G030082F00AtanDown
  have hBridge8 : (q11EdgeS004G030082F00AtanDown ^ 2) = N3.frac (9925755243840655569) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082F00AtanDown ^ 2)) = N3.frac (-9925755243840655569) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9925755243840655569) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082F00AtanH4 = N3.frac (12897176030696958437543) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_7509a992c0e65aa7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9925755243840655569 : Int) * (1 : Int) * (((11 * 2 ^ 70 : Nat) : Int) : Int) = (-9925755243840655569 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G030082F00AtanDown ^ 2)) * q11EdgeS004G030082F00AtanH5) = N3.frac (-9925755243840655569) (((11 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 70 : Nat) : Int) + (-9925755243840655569 : Int) * 9) * (((99 * 2 ^ 70 : Nat) : Int) : Int) = (12897176030696958437543 : Int) * 9 * ((11 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G030082F00AtanDown ^ 2)) * q11EdgeS004G030082F00AtanH5)) = N3.frac (12897176030696958437543) (((99 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (12897176030696958437543 : Int) * ((99 * 2 ^ 70 : Nat) : Int) = (12897176030696958437543 : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G030082F00AtanDown ^ 2)) * q11EdgeS004G030082F00AtanH5)) = q11EdgeS004G030082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082F00AtanDown ^ 2) 4 1 q11EdgeS004G030082F00AtanH5 q11EdgeS004G030082F00AtanH4 q11EdgeS004G030082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_974398dda2e316f1 : q11EdgeS004G030082F00AtanH3 = N3.frac (15232195714176249584353448575395879931873895) (((77 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS004G030082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F00AtanH3_exact : hsum (-q11EdgeS004G030082F00AtanDown ^ 2) 3 3 = q11EdgeS004G030082F00AtanH3 := by
  have hBridge1 : q11EdgeS004G030082F00AtanDown = N3.frac (-3150516663) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3150516663 : Int) * (-3150516663 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (9925755243840655569 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G030082F00AtanDown * q11EdgeS004G030082F00AtanDown) = N3.frac (9925755243840655569) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F00AtanDown ^ 2) = (q11EdgeS004G030082F00AtanDown * q11EdgeS004G030082F00AtanDown) := pow_two q11EdgeS004G030082F00AtanDown
  have hBridge8 : (q11EdgeS004G030082F00AtanDown ^ 2) = N3.frac (9925755243840655569) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082F00AtanDown ^ 2)) = N3.frac (-9925755243840655569) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9925755243840655569) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082F00AtanH3 = N3.frac (15232195714176249584353448575395879931873895) (((77 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_974398dda2e316f1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082F00AtanH4 = N3.frac (12897176030696958437543) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_7509a992c0e65aa7
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9925755243840655569 : Int) * (12897176030696958437543 : Int) * (((11 * 2 ^ 140 : Nat) : Int) : Int) = (-14223801401936260778908248149981229069663 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082F00AtanDown ^ 2)) * q11EdgeS004G030082F00AtanH4) = N3.frac (-14223801401936260778908248149981229069663) (((11 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 140 : Nat) : Int) + (-14223801401936260778908248149981229069663 : Int) * 7) * (((77 * 2 ^ 140 : Nat) : Int) : Int) = (15232195714176249584353448575395879931873895 : Int) * 7 * ((11 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G030082F00AtanDown ^ 2)) * q11EdgeS004G030082F00AtanH4)) = N3.frac (15232195714176249584353448575395879931873895) (((77 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15232195714176249584353448575395879931873895 : Int) * ((77 * 2 ^ 140 : Nat) : Int) = (15232195714176249584353448575395879931873895 : Int) * ((77 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G030082F00AtanDown ^ 2)) * q11EdgeS004G030082F00AtanH4)) = q11EdgeS004G030082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082F00AtanDown ^ 2) 3 2 q11EdgeS004G030082F00AtanH4 q11EdgeS004G030082F00AtanH3 q11EdgeS004G030082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e27da7d72347e3ec : q11EdgeS004G030082F00AtanH2 = N3.frac (17992556525900986414495237429971578984921767765572616628665076939) (((55 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS004G030082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F00AtanH2_exact : hsum (-q11EdgeS004G030082F00AtanDown ^ 2) 2 4 = q11EdgeS004G030082F00AtanH2 := by
  have hBridge1 : q11EdgeS004G030082F00AtanDown = N3.frac (-3150516663) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3150516663 : Int) * (-3150516663 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (9925755243840655569 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G030082F00AtanDown * q11EdgeS004G030082F00AtanDown) = N3.frac (9925755243840655569) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F00AtanDown ^ 2) = (q11EdgeS004G030082F00AtanDown * q11EdgeS004G030082F00AtanDown) := pow_two q11EdgeS004G030082F00AtanDown
  have hBridge8 : (q11EdgeS004G030082F00AtanDown ^ 2) = N3.frac (9925755243840655569) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082F00AtanDown ^ 2)) = N3.frac (-9925755243840655569) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9925755243840655569) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082F00AtanH2 = N3.frac (17992556525900986414495237429971578984921767765572616628665076939) (((55 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_e27da7d72347e3ec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082F00AtanH3 = N3.frac (15232195714176249584353448575395879931873895) (((77 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_974398dda2e316f1
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9925755243840655569 : Int) * (15232195714176249584353448575395879931873895 : Int) * (((11 * 2 ^ 210 : Nat) : Int) : Int) = (-21598720926456009841884715631855313977665351279352373633924465 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((77 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082F00AtanDown ^ 2)) * q11EdgeS004G030082F00AtanH3) = N3.frac (-21598720926456009841884715631855313977665351279352373633924465) (((11 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 210 : Nat) : Int) + (-21598720926456009841884715631855313977665351279352373633924465 : Int) * 5) * (((55 * 2 ^ 210 : Nat) : Int) : Int) = (17992556525900986414495237429971578984921767765572616628665076939 : Int) * 5 * ((11 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G030082F00AtanDown ^ 2)) * q11EdgeS004G030082F00AtanH3)) = N3.frac (17992556525900986414495237429971578984921767765572616628665076939) (((55 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (17992556525900986414495237429971578984921767765572616628665076939 : Int) * ((55 * 2 ^ 210 : Nat) : Int) = (17992556525900986414495237429971578984921767765572616628665076939 : Int) * ((55 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G030082F00AtanDown ^ 2)) * q11EdgeS004G030082F00AtanH3)) = q11EdgeS004G030082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082F00AtanDown ^ 2) 2 3 q11EdgeS004G030082F00AtanH3 q11EdgeS004G030082F00AtanH2 q11EdgeS004G030082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_83cea3a61d840931 : q11EdgeS004G030082F00AtanH1 = N3.frac (106311019935553915528430623382020512837972200018679597732347718501156534856861715929807) (((165 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS004G030082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F00AtanH1_exact : hsum (-q11EdgeS004G030082F00AtanDown ^ 2) 1 5 = q11EdgeS004G030082F00AtanH1 := by
  have hBridge1 : q11EdgeS004G030082F00AtanDown = N3.frac (-3150516663) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3150516663 : Int) * (-3150516663 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (9925755243840655569 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G030082F00AtanDown * q11EdgeS004G030082F00AtanDown) = N3.frac (9925755243840655569) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F00AtanDown ^ 2) = (q11EdgeS004G030082F00AtanDown * q11EdgeS004G030082F00AtanDown) := pow_two q11EdgeS004G030082F00AtanDown
  have hBridge8 : (q11EdgeS004G030082F00AtanDown ^ 2) = N3.frac (9925755243840655569) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082F00AtanDown ^ 2)) = N3.frac (-9925755243840655569) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9925755243840655569) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082F00AtanH1 = N3.frac (106311019935553915528430623382020512837972200018679597732347718501156534856861715929807) (((165 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_83cea3a61d840931
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082F00AtanH2 = N3.frac (17992556525900986414495237429971578984921767765572616628665076939) (((55 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_e27da7d72347e3ec
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-9925755243840655569 : Int) * (17992556525900986414495237429971578984921767765572616628665076939 : Int) * (((55 * 2 ^ 280 : Nat) : Int) : Int) = (-178589712287061124046593831091009009120058709729358645500654678161066943141583823291 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((55 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082F00AtanDown ^ 2)) * q11EdgeS004G030082F00AtanH2) = N3.frac (-178589712287061124046593831091009009120058709729358645500654678161066943141583823291) (((55 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 280 : Nat) : Int) + (-178589712287061124046593831091009009120058709729358645500654678161066943141583823291 : Int) * 3) * (((165 * 2 ^ 280 : Nat) : Int) : Int) = (106311019935553915528430623382020512837972200018679597732347718501156534856861715929807 : Int) * 3 * ((55 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G030082F00AtanDown ^ 2)) * q11EdgeS004G030082F00AtanH2)) = N3.frac (106311019935553915528430623382020512837972200018679597732347718501156534856861715929807) (((165 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (106311019935553915528430623382020512837972200018679597732347718501156534856861715929807 : Int) * ((165 * 2 ^ 280 : Nat) : Int) = (106311019935553915528430623382020512837972200018679597732347718501156534856861715929807 : Int) * ((165 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G030082F00AtanDown ^ 2)) * q11EdgeS004G030082F00AtanH2)) = q11EdgeS004G030082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082F00AtanDown ^ 2) 1 4 q11EdgeS004G030082F00AtanH2 q11EdgeS004G030082F00AtanH1 q11EdgeS004G030082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1c01c6f065956371 : q11EdgeS004G030082F00AtanH0 = N3.frac (125790684824919475555221684976353255317607311560117751458986764104456651365392781442056213131194449671289259) (((55 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS004G030082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F00AtanH0_exact : hsum (-q11EdgeS004G030082F00AtanDown ^ 2) 0 6 = q11EdgeS004G030082F00AtanH0 := by
  have hBridge1 : q11EdgeS004G030082F00AtanDown = N3.frac (-3150516663) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3150516663 : Int) * (-3150516663 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (9925755243840655569 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G030082F00AtanDown * q11EdgeS004G030082F00AtanDown) = N3.frac (9925755243840655569) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F00AtanDown ^ 2) = (q11EdgeS004G030082F00AtanDown * q11EdgeS004G030082F00AtanDown) := pow_two q11EdgeS004G030082F00AtanDown
  have hBridge8 : (q11EdgeS004G030082F00AtanDown ^ 2) = N3.frac (9925755243840655569) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082F00AtanDown ^ 2)) = N3.frac (-9925755243840655569) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9925755243840655569) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082F00AtanH0 = N3.frac (125790684824919475555221684976353255317607311560117751458986764104456651365392781442056213131194449671289259) (((55 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_1c01c6f065956371
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082F00AtanH1 = N3.frac (106311019935553915528430623382020512837972200018679597732347718501156534856861715929807) (((165 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_83cea3a61d840931
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-9925755243840655569 : Int) * (106311019935553915528430623382020512837972200018679597732347718501156534856861715929807 : Int) * (((55 * 2 ^ 350 : Nat) : Int) : Int) = (-351739054534457583373464265261526426203762844137710346580622061824106819473883001794807289862463089215061 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((165 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082F00AtanDown ^ 2)) * q11EdgeS004G030082F00AtanH1) = N3.frac (-351739054534457583373464265261526426203762844137710346580622061824106819473883001794807289862463089215061) (((55 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 350 : Nat) : Int) + (-351739054534457583373464265261526426203762844137710346580622061824106819473883001794807289862463089215061 : Int) * 1) * (((55 * 2 ^ 350 : Nat) : Int) : Int) = (125790684824919475555221684976353255317607311560117751458986764104456651365392781442056213131194449671289259 : Int) * 1 * ((55 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G030082F00AtanDown ^ 2)) * q11EdgeS004G030082F00AtanH1)) = N3.frac (125790684824919475555221684976353255317607311560117751458986764104456651365392781442056213131194449671289259) (((55 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (125790684824919475555221684976353255317607311560117751458986764104456651365392781442056213131194449671289259 : Int) * ((55 * 2 ^ 350 : Nat) : Int) = (125790684824919475555221684976353255317607311560117751458986764104456651365392781442056213131194449671289259 : Int) * ((55 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G030082F00AtanDown ^ 2)) * q11EdgeS004G030082F00AtanH1)) = q11EdgeS004G030082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082F00AtanDown ^ 2) 0 5 q11EdgeS004G030082F00AtanH1 q11EdgeS004G030082F00AtanH0 q11EdgeS004G030082F00AtanH1_exact hBridge33
theorem q11EdgeS004G030082F00AtanP0_exact : (q11EdgeS004G030082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G030082F00AtanP0 := by
  have hBridge1 : q11EdgeS004G030082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G030082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c11574a8eac5712b : q11EdgeS004G030082F00AtanP1 = N3.frac (9925755243840655569) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS004G030082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F00AtanP1_exact : (q11EdgeS004G030082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G030082F00AtanP1 := by
  have hBridge1 : q11EdgeS004G030082F00AtanP1 = N3.frac (9925755243840655569) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_c11574a8eac5712b
  have hBridge2 : q11EdgeS004G030082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G030082F00AtanDown = N3.frac (-3150516663) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3150516663 : Int) * (-3150516663 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (9925755243840655569 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G030082F00AtanDown * q11EdgeS004G030082F00AtanDown) = N3.frac (9925755243840655569) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082F00AtanDown ^ 2) = (q11EdgeS004G030082F00AtanDown * q11EdgeS004G030082F00AtanDown) := pow_two q11EdgeS004G030082F00AtanDown
  have hBridge10 : (q11EdgeS004G030082F00AtanDown ^ 2) = N3.frac (9925755243840655569) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9925755243840655569 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (9925755243840655569 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082F00AtanP0 * (q11EdgeS004G030082F00AtanDown ^ 2)) = N3.frac (9925755243840655569) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9925755243840655569 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (9925755243840655569 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082F00AtanP0 * (q11EdgeS004G030082F00AtanDown ^ 2)) = q11EdgeS004G030082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082F00AtanDown ^ 2) 0 q11EdgeS004G030082F00AtanP0 q11EdgeS004G030082F00AtanP1 q11EdgeS004G030082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a6cd17109ec54b1b : q11EdgeS004G030082F00AtanP2 = N3.frac (98520617160630271892824498319690713761) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS004G030082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F00AtanP2_exact : (q11EdgeS004G030082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G030082F00AtanP2 := by
  have hBridge1 : q11EdgeS004G030082F00AtanP2 = N3.frac (98520617160630271892824498319690713761) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_a6cd17109ec54b1b
  have hBridge2 : q11EdgeS004G030082F00AtanP1 = N3.frac (9925755243840655569) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_c11574a8eac5712b
  have hBridge3 : q11EdgeS004G030082F00AtanDown = N3.frac (-3150516663) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3150516663 : Int) * (-3150516663 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (9925755243840655569 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G030082F00AtanDown * q11EdgeS004G030082F00AtanDown) = N3.frac (9925755243840655569) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082F00AtanDown ^ 2) = (q11EdgeS004G030082F00AtanDown * q11EdgeS004G030082F00AtanDown) := pow_two q11EdgeS004G030082F00AtanDown
  have hBridge10 : (q11EdgeS004G030082F00AtanDown ^ 2) = N3.frac (9925755243840655569) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9925755243840655569 : Int) * (9925755243840655569 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (98520617160630271892824498319690713761 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082F00AtanP1 * (q11EdgeS004G030082F00AtanDown ^ 2)) = N3.frac (98520617160630271892824498319690713761) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (98520617160630271892824498319690713761 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (98520617160630271892824498319690713761 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082F00AtanP1 * (q11EdgeS004G030082F00AtanDown ^ 2)) = q11EdgeS004G030082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082F00AtanDown ^ 2) 1 q11EdgeS004G030082F00AtanP1 q11EdgeS004G030082F00AtanP2 q11EdgeS004G030082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ba12395eff27be79 : q11EdgeS004G030082F00AtanP3 = N3.frac (977891532408543599902119103892201877903737139803769585009) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS004G030082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F00AtanP3_exact : (q11EdgeS004G030082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G030082F00AtanP3 := by
  have hBridge1 : q11EdgeS004G030082F00AtanP3 = N3.frac (977891532408543599902119103892201877903737139803769585009) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_ba12395eff27be79
  have hBridge2 : q11EdgeS004G030082F00AtanP2 = N3.frac (98520617160630271892824498319690713761) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_a6cd17109ec54b1b
  have hBridge3 : q11EdgeS004G030082F00AtanDown = N3.frac (-3150516663) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3150516663 : Int) * (-3150516663 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (9925755243840655569 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G030082F00AtanDown * q11EdgeS004G030082F00AtanDown) = N3.frac (9925755243840655569) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082F00AtanDown ^ 2) = (q11EdgeS004G030082F00AtanDown * q11EdgeS004G030082F00AtanDown) := pow_two q11EdgeS004G030082F00AtanDown
  have hBridge10 : (q11EdgeS004G030082F00AtanDown ^ 2) = N3.frac (9925755243840655569) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (98520617160630271892824498319690713761 : Int) * (9925755243840655569 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (977891532408543599902119103892201877903737139803769585009 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082F00AtanP2 * (q11EdgeS004G030082F00AtanDown ^ 2)) = N3.frac (977891532408543599902119103892201877903737139803769585009) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (977891532408543599902119103892201877903737139803769585009 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (977891532408543599902119103892201877903737139803769585009 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082F00AtanP2 * (q11EdgeS004G030082F00AtanDown ^ 2)) = q11EdgeS004G030082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082F00AtanDown ^ 2) 2 q11EdgeS004G030082F00AtanP2 q11EdgeS004G030082F00AtanP3 q11EdgeS004G030082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b125247d4ccc9a53 : q11EdgeS004G030082F00AtanP4 = N3.frac (9706312005711476017319739142705508776005733849033124622055186421017634765121) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS004G030082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F00AtanP4_exact : (q11EdgeS004G030082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G030082F00AtanP4 := by
  have hBridge1 : q11EdgeS004G030082F00AtanP4 = N3.frac (9706312005711476017319739142705508776005733849033124622055186421017634765121) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_b125247d4ccc9a53
  have hBridge2 : q11EdgeS004G030082F00AtanP3 = N3.frac (977891532408543599902119103892201877903737139803769585009) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_ba12395eff27be79
  have hBridge3 : q11EdgeS004G030082F00AtanDown = N3.frac (-3150516663) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3150516663 : Int) * (-3150516663 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (9925755243840655569 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G030082F00AtanDown * q11EdgeS004G030082F00AtanDown) = N3.frac (9925755243840655569) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082F00AtanDown ^ 2) = (q11EdgeS004G030082F00AtanDown * q11EdgeS004G030082F00AtanDown) := pow_two q11EdgeS004G030082F00AtanDown
  have hBridge10 : (q11EdgeS004G030082F00AtanDown ^ 2) = N3.frac (9925755243840655569) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (977891532408543599902119103892201877903737139803769585009 : Int) * (9925755243840655569 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (9706312005711476017319739142705508776005733849033124622055186421017634765121 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082F00AtanP3 * (q11EdgeS004G030082F00AtanDown ^ 2)) = N3.frac (9706312005711476017319739142705508776005733849033124622055186421017634765121) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9706312005711476017319739142705508776005733849033124622055186421017634765121 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (9706312005711476017319739142705508776005733849033124622055186421017634765121 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082F00AtanP3 * (q11EdgeS004G030082F00AtanDown ^ 2)) = q11EdgeS004G030082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082F00AtanDown ^ 2) 3 q11EdgeS004G030082F00AtanP3 q11EdgeS004G030082F00AtanP4 q11EdgeS004G030082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b72d1479ae3560da : q11EdgeS004G030082F00AtanP5 = N3.frac (96342477289044194266233071724271308102364097029630700934158161532759906355520492591909975608849) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS004G030082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F00AtanP5_exact : (q11EdgeS004G030082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G030082F00AtanP5 := by
  have hBridge1 : q11EdgeS004G030082F00AtanP5 = N3.frac (96342477289044194266233071724271308102364097029630700934158161532759906355520492591909975608849) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_b72d1479ae3560da
  have hBridge2 : q11EdgeS004G030082F00AtanP4 = N3.frac (9706312005711476017319739142705508776005733849033124622055186421017634765121) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_b125247d4ccc9a53
  have hBridge3 : q11EdgeS004G030082F00AtanDown = N3.frac (-3150516663) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3150516663 : Int) * (-3150516663 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (9925755243840655569 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G030082F00AtanDown * q11EdgeS004G030082F00AtanDown) = N3.frac (9925755243840655569) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082F00AtanDown ^ 2) = (q11EdgeS004G030082F00AtanDown * q11EdgeS004G030082F00AtanDown) := pow_two q11EdgeS004G030082F00AtanDown
  have hBridge10 : (q11EdgeS004G030082F00AtanDown ^ 2) = N3.frac (9925755243840655569) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9706312005711476017319739142705508776005733849033124622055186421017634765121 : Int) * (9925755243840655569 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (96342477289044194266233071724271308102364097029630700934158161532759906355520492591909975608849 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082F00AtanP4 * (q11EdgeS004G030082F00AtanDown ^ 2)) = N3.frac (96342477289044194266233071724271308102364097029630700934158161532759906355520492591909975608849) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (96342477289044194266233071724271308102364097029630700934158161532759906355520492591909975608849 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (96342477289044194266233071724271308102364097029630700934158161532759906355520492591909975608849 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082F00AtanP4 * (q11EdgeS004G030082F00AtanDown ^ 2)) = q11EdgeS004G030082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082F00AtanDown ^ 2) 4 q11EdgeS004G030082F00AtanP4 q11EdgeS004G030082F00AtanP5 q11EdgeS004G030082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a5605f11e82b5d68 : q11EdgeS004G030082F00AtanP6 = N3.frac (956271849156329677761064474124207687148493924409984856384600776378706117587812742555779895774547444287540077530081) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS004G030082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F00AtanP6_exact : (q11EdgeS004G030082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G030082F00AtanP6 := by
  have hBridge1 : q11EdgeS004G030082F00AtanP6 = N3.frac (956271849156329677761064474124207687148493924409984856384600776378706117587812742555779895774547444287540077530081) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_a5605f11e82b5d68
  have hBridge2 : q11EdgeS004G030082F00AtanP5 = N3.frac (96342477289044194266233071724271308102364097029630700934158161532759906355520492591909975608849) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_b72d1479ae3560da
  have hBridge3 : q11EdgeS004G030082F00AtanDown = N3.frac (-3150516663) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3150516663 : Int) * (-3150516663 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (9925755243840655569 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G030082F00AtanDown * q11EdgeS004G030082F00AtanDown) = N3.frac (9925755243840655569) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082F00AtanDown ^ 2) = (q11EdgeS004G030082F00AtanDown * q11EdgeS004G030082F00AtanDown) := pow_two q11EdgeS004G030082F00AtanDown
  have hBridge10 : (q11EdgeS004G030082F00AtanDown ^ 2) = N3.frac (9925755243840655569) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (96342477289044194266233071724271308102364097029630700934158161532759906355520492591909975608849 : Int) * (9925755243840655569 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (956271849156329677761064474124207687148493924409984856384600776378706117587812742555779895774547444287540077530081 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082F00AtanP5 * (q11EdgeS004G030082F00AtanDown ^ 2)) = N3.frac (956271849156329677761064474124207687148493924409984856384600776378706117587812742555779895774547444287540077530081) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (956271849156329677761064474124207687148493924409984856384600776378706117587812742555779895774547444287540077530081 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (956271849156329677761064474124207687148493924409984856384600776378706117587812742555779895774547444287540077530081 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082F00AtanP5 * (q11EdgeS004G030082F00AtanDown ^ 2)) = q11EdgeS004G030082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082F00AtanDown ^ 2) 5 q11EdgeS004G030082F00AtanP5 q11EdgeS004G030082F00AtanP6 q11EdgeS004G030082F00AtanP5_exact hBridge19
def q11EdgeS004G030082F00AtanSeries : QI := ⟨((-6082376663605223961081422333816315196173579392296307349199758283308864159610979844170751618284259978600427664878727016612641469317490462769 : Rat) / (715 * 2 ^ 455)), ((-6082376663544392716274275049734648065225002165379708010297804394949235193732382002610401955359112633546439129357879153378582060037318586319 : Rat) / (715 * 2 ^ 455))⟩
def q11EdgeS004G030082F00AtanShifted : QI := ⟨((2361258709955016895175573069596750475549080053650479331373224162274989598186510005284167714909620534462564306697725794142445343878178861602067207917482143 : Rat) / (68187713623046875 * 2 ^ 455)), ((472251741992163642952535336196594683457663974860774224617502177000166458965983180572469257905273211258754345800035795744729386983521082628001581818272941 : Rat) / (13637542724609375 * 2 ^ 455))⟩
def q11EdgeS004G030082F00AtanPositive : QI := ⟨((1520733250150211695652147151235762724398872385286438831131296901224871452376834317236879236603492240488767615393481464230526974088983037060122480997213011 : Rat) / (13637542724609375 * 2 ^ 455)), ((7603666250756859797879558708865778685727178805352182824938084068992499300147527770164806025395503081402622806475691862507270616937740193700276570525454177 : Rat) / (68187713623046875 * 2 ^ 455))⟩
def q11EdgeS004G030082F00AtanValue : QI := ⟨((164732287809 : Rat) / 137438953472), ((658929151237 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_177d24a8ba821cc8 : q11EdgeS004G030082F00AtanSeries.lo = N3.frac (-6082376663605223961081422333816315196173579392296307349199758283308864159610979844170751618284259978600427664878727016612641469317490462769) (((715 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G030082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_65ce88a08c614a04 : q11EdgeS004G030082F00AtanSeries.hi = N3.frac (-6082376663544392716274275049734648065225002165379708010297804394949235193732382002610401955359112633546439129357879153378582060037318586319) (((715 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G030082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F00AtanSeries_exact : atser q11EdgeS004G030082F00AtanRatio = q11EdgeS004G030082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G030082F00AtanRatio q11EdgeS004G030082F00AtanDown q11EdgeS004G030082F00AtanUp q11EdgeS004G030082F00AtanH0 q11EdgeS004G030082F00AtanP6 q11EdgeS004G030082F00AtanSeries
    q11EdgeS004G030082F00AtanDown_exact q11EdgeS004G030082F00AtanUp_exact q11EdgeS004G030082F00AtanH0_exact q11EdgeS004G030082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082F00AtanDown = N3.frac (-3150516663) (34359738368) := rfl
  have hBridge5 : q11EdgeS004G030082F00AtanUp = N3.frac (-100816533215) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G030082F00AtanH0 = N3.frac (125790684824919475555221684976353255317607311560117751458986764104456651365392781442056213131194449671289259) (((55 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_1c01c6f065956371
  have hBridge7 : q11EdgeS004G030082F00AtanP6 = N3.frac (956271849156329677761064474124207687148493924409984856384600776378706117587812742555779895774547444287540077530081) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_a5605f11e82b5d68
  have hInt8 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-3150516663 : Int) * 1 < (0 : Int) * 34359738368 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3150516662 rfl
  have hBridge11 : q11EdgeS004G030082F00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (-3150516663 : Int) * (125790684824919475555221684976353255317607311560117751458986764104456651365392781442056213131194449671289259 : Int) * (((55 * 2 ^ 385 : Nat) : Int) : Int) = (-396305648591090045369947095176937691852415192360783502213630361407540952687851659473115268452507518782511683172422717 : Int) * 34359738368 * ((55 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G030082F00AtanDown * q11EdgeS004G030082F00AtanH0) = N3.frac (-396305648591090045369947095176937691852415192360783502213630361407540952687851659473115268452507518782511683172422717) (((55 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G030082F00AtanDown) = N3.frac (3150516663) (34359738368) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-3150516663) (34359738368))
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (3150516663 : Int) * (956271849156329677761064474124207687148493924409984856384600776378706117587812742555779895774547444287540077530081 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (3012750395124839141707654158345648650034021064207919733617346682583850421840441411145713768598115014511959177538832074239703 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G030082F00AtanDown) * q11EdgeS004G030082F00AtanP6) = N3.frac (3012750395124839141707654158345648650034021064207919733617346682583850421840441411145713768598115014511959177538832074239703) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3012750395124839141707654158345648650034021064207919733617346682583850421840441411145713768598115014511959177538832074239703 : Int) * 1 * (((13 * 2 ^ 455 : Nat) : Int) : Int) = (3012750395124839141707654158345648650034021064207919733617346682583850421840441411145713768598115014511959177538832074239703 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G030082F00AtanDown) * q11EdgeS004G030082F00AtanP6) / (13 : Rat)) = N3.frac (3012750395124839141707654158345648650034021064207919733617346682583850421840441411145713768598115014511959177538832074239703) (((13 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((55 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((715 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt33 : ((-396305648591090045369947095176937691852415192360783502213630361407540952687851659473115268452507518782511683172422717 : Int) * ((13 * 2 ^ 455 : Nat) : Int) - (3012750395124839141707654158345648650034021064207919733617346682583850421840441411145713768598115014511959177538832074239703 : Int) * ((55 * 2 ^ 385 : Nat) : Int)) * (((715 * 2 ^ 455 : Nat) : Int) : Int) = (-6082376663605223961081422333816315196173579392296307349199758283308864159610979844170751618284259978600427664878727016612641469317490462769 : Int) * ((55 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G030082F00AtanDown * q11EdgeS004G030082F00AtanH0) - (((-q11EdgeS004G030082F00AtanDown) * q11EdgeS004G030082F00AtanP6) / (13 : Rat))) = N3.frac (-6082376663605223961081422333816315196173579392296307349199758283308864159610979844170751618284259978600427664878727016612641469317490462769) (((715 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((55 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt36 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((715 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt38 : ((-396305648591090045369947095176937691852415192360783502213630361407540952687851659473115268452507518782511683172422717 : Int) * ((13 * 2 ^ 455 : Nat) : Int) + (3012750395124839141707654158345648650034021064207919733617346682583850421840441411145713768598115014511959177538832074239703 : Int) * ((55 * 2 ^ 385 : Nat) : Int)) * (((715 * 2 ^ 455 : Nat) : Int) : Int) = (-6082376663604892558537958601510727354216161370944803606882695412138166251475895620624349169729033950085881872227130701103112197789324095439 : Int) * ((55 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G030082F00AtanDown * q11EdgeS004G030082F00AtanH0) + (((-q11EdgeS004G030082F00AtanDown) * q11EdgeS004G030082F00AtanP6) / (13 : Rat))) = N3.frac (-6082376663604892558537958601510727354216161370944803606882695412138166251475895620624349169729033950085881872227130701103112197789324095439) (((715 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-100816533215 : Int) * 34359738368 - (-3150516663 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge44 : (q11EdgeS004G030082F00AtanUp - q11EdgeS004G030082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((715 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((715 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt48 : ((-6082376663604892558537958601510727354216161370944803606882695412138166251475895620624349169729033950085881872227130701103112197789324095439 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 455 : Nat) : Int)) * (((715 * 2 ^ 455 : Nat) : Int) : Int) = (-6082376663544392716274275049734648065225002165379708010297804394949235193732382002610401955359112633546439129357879153378582060037318586319 : Int) * ((715 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G030082F00AtanDown * q11EdgeS004G030082F00AtanH0) + (((-q11EdgeS004G030082F00AtanDown) * q11EdgeS004G030082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G030082F00AtanUp - q11EdgeS004G030082F00AtanDown)) = N3.frac (-6082376663544392716274275049734648065225002165379708010297804394949235193732382002610401955359112633546439129357879153378582060037318586319) (((715 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G030082F00AtanSeries.lo = N3.frac (-6082376663605223961081422333816315196173579392296307349199758283308864159610979844170751618284259978600427664878727016612641469317490462769) (((715 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_177d24a8ba821cc8
  have hBridge53 : q11EdgeS004G030082F00AtanSeries.hi = N3.frac (-6082376663544392716274275049734648065225002165379708010297804394949235193732382002610401955359112633546439129357879153378582060037318586319) (((715 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_65ce88a08c614a04
  have hInt54 : (((715 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (((715 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt56 : (-6082376663605223961081422333816315196173579392296307349199758283308864159610979844170751618284259978600427664878727016612641469317490462769 : Int) * ((715 * 2 ^ 455 : Nat) : Int) = (-6082376663605223961081422333816315196173579392296307349199758283308864159610979844170751618284259978600427664878727016612641469317490462769 : Int) * ((715 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G030082F00AtanDown * q11EdgeS004G030082F00AtanH0) - (((-q11EdgeS004G030082F00AtanDown) * q11EdgeS004G030082F00AtanP6) / (13 : Rat))) = q11EdgeS004G030082F00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((715 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (((715 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt60 : (-6082376663544392716274275049734648065225002165379708010297804394949235193732382002610401955359112633546439129357879153378582060037318586319 : Int) * ((715 * 2 ^ 455 : Nat) : Int) = (-6082376663544392716274275049734648065225002165379708010297804394949235193732382002610401955359112633546439129357879153378582060037318586319 : Int) * ((715 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G030082F00AtanDown * q11EdgeS004G030082F00AtanH0) + (((-q11EdgeS004G030082F00AtanDown) * q11EdgeS004G030082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G030082F00AtanUp - q11EdgeS004G030082F00AtanDown)) = q11EdgeS004G030082F00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_2b8888243f303abb : q11EdgeS004G030082F00AtanShifted.lo = N3.frac (2361258709955016895175573069596750475549080053650479331373224162274989598186510005284167714909620534462564306697725794142445343878178861602067207917482143) (((68187713623046875 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G030082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_922a6639405bdf83 : q11EdgeS004G030082F00AtanShifted.hi = N3.frac (472251741992163642952535336196594683457663974860774224617502177000166458965983180572469257905273211258754345800035795744729386983521082628001581818272941) (((13637542724609375 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G030082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F00AtanShifted_exact : atanS q11EdgeS004G030082F00AtanReduced = q11EdgeS004G030082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G030082F00AtanReduced q11EdgeS004G030082F00AtanRatio q11EdgeS004G030082F00AtanIndex q11EdgeS004G030082F00AtanSeries q11EdgeS004G030082F00AtanShifted
    q11EdgeS004G030082F00AtanIndex_exact q11EdgeS004G030082F00AtanRatio_exact q11EdgeS004G030082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G030082F00AtanSeries.lo = N3.frac (-6082376663605223961081422333816315196173579392296307349199758283308864159610979844170751618284259978600427664878727016612641469317490462769) (((715 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_177d24a8ba821cc8
  have hBridge9 : q11EdgeS004G030082F00AtanSeries.hi = N3.frac (-6082376663544392716274275049734648065225002165379708010297804394949235193732382002610401955359112633546439129357879153378582060037318586319) (((715 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_65ce88a08c614a04
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((715 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt12 : (((68187713623046875 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : ((463647609000806116214 : Int) * ((715 * 2 ^ 455 : Nat) : Int) + (-6082376663605223961081422333816315196173579392296307349199758283308864159610979844170751618284259978600427664878727016612641469317490462769 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 455 : Nat) : Int) : Int) = (2361258709955016895175573069596750475549080053650479331373224162274989598186510005284167714909620534462564306697725794142445343878178861602067207917482143 : Int) * 1000000000000000000000 * ((715 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G030082F00AtanSeries.lo) = N3.frac (2361258709955016895175573069596750475549080053650479331373224162274989598186510005284167714909620534462564306697725794142445343878178861602067207917482143) (((68187713623046875 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((715 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt17 : (((13637542724609375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt18 : ((463647609000806116215 : Int) * ((715 * 2 ^ 455 : Nat) : Int) + (-6082376663544392716274275049734648065225002165379708010297804394949235193732382002610401955359112633546439129357879153378582060037318586319 : Int) * 1000000000000000000000) * (((13637542724609375 * 2 ^ 455 : Nat) : Int) : Int) = (472251741992163642952535336196594683457663974860774224617502177000166458965983180572469257905273211258754345800035795744729386983521082628001581818272941 : Int) * 1000000000000000000000 * ((715 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G030082F00AtanSeries.hi) = N3.frac (472251741992163642952535336196594683457663974860774224617502177000166458965983180572469257905273211258754345800035795744729386983521082628001581818272941) (((13637542724609375 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G030082F00AtanShifted.lo = N3.frac (2361258709955016895175573069596750475549080053650479331373224162274989598186510005284167714909620534462564306697725794142445343878178861602067207917482143) (((68187713623046875 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_2b8888243f303abb
  have hBridge21 : q11EdgeS004G030082F00AtanShifted.hi = N3.frac (472251741992163642952535336196594683457663974860774224617502177000166458965983180572469257905273211258754345800035795744729386983521082628001581818272941) (((13637542724609375 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_922a6639405bdf83
  have hInt22 : (((68187713623046875 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt23 : (((68187713623046875 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt24 : (2361258709955016895175573069596750475549080053650479331373224162274989598186510005284167714909620534462564306697725794142445343878178861602067207917482143 : Int) * ((68187713623046875 * 2 ^ 455 : Nat) : Int) = (2361258709955016895175573069596750475549080053650479331373224162274989598186510005284167714909620534462564306697725794142445343878178861602067207917482143 : Int) * ((68187713623046875 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G030082F00AtanSeries.lo) = q11EdgeS004G030082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((13637542724609375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt27 : (((13637542724609375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt28 : (472251741992163642952535336196594683457663974860774224617502177000166458965983180572469257905273211258754345800035795744729386983521082628001581818272941 : Int) * ((13637542724609375 * 2 ^ 455 : Nat) : Int) = (472251741992163642952535336196594683457663974860774224617502177000166458965983180572469257905273211258754345800035795744729386983521082628001581818272941 : Int) * ((13637542724609375 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G030082F00AtanSeries.hi) = q11EdgeS004G030082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G030082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d2ee371751ed465a : q11EdgeS004G030082F00AtanPositive.lo = N3.frac (1520733250150211695652147151235762724398872385286438831131296901224871452376834317236879236603492240488767615393481464230526974088983037060122480997213011) (((13637542724609375 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G030082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0af3b1ba7673a96d : q11EdgeS004G030082F00AtanPositive.hi = N3.frac (7603666250756859797879558708865778685727178805352182824938084068992499300147527770164806025395503081402622806475691862507270616937740193700276570525454177) (((68187713623046875 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G030082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F00AtanPositive_exact : atanP q11EdgeS004G030082F00AtanMagnitude = q11EdgeS004G030082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G030082F00AtanMagnitude q11EdgeS004G030082F00AtanReduced q11EdgeS004G030082F00AtanShifted q11EdgeS004G030082F00AtanPositive
    q11EdgeS004G030082F00AtanReduced_exact q11EdgeS004G030082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082F00AtanMagnitude = N3.frac (14988829692241126606149) (5851776678550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5851776678550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5851776678549999999999 rfl
  have hInt7 : (1 : Int) * 5851776678550000000000 < (14988829692241126606149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9137053013691126606148 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G030082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G030082F00AtanShifted.lo = N3.frac (2361258709955016895175573069596750475549080053650479331373224162274989598186510005284167714909620534462564306697725794142445343878178861602067207917482143) (((68187713623046875 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_2b8888243f303abb
  have hBridge24 : q11EdgeS004G030082F00AtanShifted.hi = N3.frac (472251741992163642952535336196594683457663974860774224617502177000166458965983180572469257905273211258754345800035795744729386983521082628001581818272941) (((13637542724609375 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_922a6639405bdf83
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((13637542724609375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt32 : (((13637542724609375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((13637542724609375 * 2 ^ 455 : Nat) : Int) - (472251741992163642952535336196594683457663974860774224617502177000166458965983180572469257905273211258754345800035795744729386983521082628001581818272941 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 455 : Nat) : Int) : Int) = (1520733250150211695652147151235762724398872385286438831131296901224871452376834317236879236603492240488767615393481464230526974088983037060122480997213011 : Int) * 100000000000000000000 * ((13637542724609375 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G030082F00AtanShifted.hi) = N3.frac (1520733250150211695652147151235762724398872385286438831131296901224871452376834317236879236603492240488767615393481464230526974088983037060122480997213011) (((13637542724609375 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((68187713623046875 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt42 : (((68187713623046875 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt43 : ((314159265358979323847 : Int) * ((68187713623046875 * 2 ^ 455 : Nat) : Int) - (2361258709955016895175573069596750475549080053650479331373224162274989598186510005284167714909620534462564306697725794142445343878178861602067207917482143 : Int) * 200000000000000000000) * (((68187713623046875 * 2 ^ 455 : Nat) : Int) : Int) = (7603666250756859797879558708865778685727178805352182824938084068992499300147527770164806025395503081402622806475691862507270616937740193700276570525454177 : Int) * 200000000000000000000 * ((68187713623046875 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G030082F00AtanShifted.lo) = N3.frac (7603666250756859797879558708865778685727178805352182824938084068992499300147527770164806025395503081402622806475691862507270616937740193700276570525454177) (((68187713623046875 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G030082F00AtanPositive.lo = N3.frac (1520733250150211695652147151235762724398872385286438831131296901224871452376834317236879236603492240488767615393481464230526974088983037060122480997213011) (((13637542724609375 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_d2ee371751ed465a
  have hBridge46 : q11EdgeS004G030082F00AtanPositive.hi = N3.frac (7603666250756859797879558708865778685727178805352182824938084068992499300147527770164806025395503081402622806475691862507270616937740193700276570525454177) (((68187713623046875 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_0af3b1ba7673a96d
  have hInt47 : (((13637542724609375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (1520733250150211695652147151235762724398872385286438831131296901224871452376834317236879236603492240488767615393481464230526974088983037060122480997213011 : Int) * ((13637542724609375 * 2 ^ 455 : Nat) : Int) = (1520733250150211695652147151235762724398872385286438831131296901224871452376834317236879236603492240488767615393481464230526974088983037060122480997213011 : Int) * ((13637542724609375 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G030082F00AtanShifted.hi) = q11EdgeS004G030082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((68187713623046875 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt52 : (((68187713623046875 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt53 : (7603666250756859797879558708865778685727178805352182824938084068992499300147527770164806025395503081402622806475691862507270616937740193700276570525454177 : Int) * ((68187713623046875 * 2 ^ 455 : Nat) : Int) = (7603666250756859797879558708865778685727178805352182824938084068992499300147527770164806025395503081402622806475691862507270616937740193700276570525454177 : Int) * ((68187713623046875 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G030082F00AtanShifted.lo) = q11EdgeS004G030082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G030082F00AtanValue_exact : atanI q11EdgeS004G030082F00AtanArgument = q11EdgeS004G030082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G030082F00AtanArgument q11EdgeS004G030082F00AtanMagnitude q11EdgeS004G030082F00AtanPositive q11EdgeS004G030082F00AtanValue
    q11EdgeS004G030082F00AtanMagnitude_exact q11EdgeS004G030082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082F00AtanArgument = N3.frac (14988829692241126606149) (5851776678550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5851776678550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5851776678549999999999 rfl
  have hInt7 : (0 : Int) * 5851776678550000000000 ≤ (14988829692241126606149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14988829692241126606149 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G030082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G030082F00AtanPositive.lo = N3.frac (1520733250150211695652147151235762724398872385286438831131296901224871452376834317236879236603492240488767615393481464230526974088983037060122480997213011) (((13637542724609375 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_d2ee371751ed465a
  have hBridge10 : q11EdgeS004G030082F00AtanPositive.hi = N3.frac (7603666250756859797879558708865778685727178805352182824938084068992499300147527770164806025395503081402622806475691862507270616937740193700276570525454177) (((68187713623046875 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_0af3b1ba7673a96d
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1317858302472 : Int) * ((13637542724609375 * 2 ^ 455 : Nat) : Int) ≤ (1520733250150211695652147151235762724398872385286438831131296901224871452376834317236879236603492240488767615393481464230526974088983037060122480997213011 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 705725026181476351082887400927990465199820429390919160714189816705688048318343527211381348128726178254644947182425350155205267218749859177305444016193536 rfl
  have hInt13 : (1520733250150211695652147151235762724398872385286438831131296901224871452376834317236879236603492240488767615393481464230526974088983037060122480997213011 : Int) * 1099511627776 < ((1317858302472 : Int)+1) * ((13637542724609375 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 563048625848208528660194929735884637492693176301054504083821639383562662133510757891710940104528092682721270953512924313733307401512540822694555983806463 rfl
  have hBridge14 : (rdn q11EdgeS004G030082F00AtanPositive.lo) = N3.frac (1317858302472) 1099511627776 := root129_rdn_cert (1317858302472 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((68187713623046875 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt16 : ((1317858302474 : Int)-1) * ((68187713623046875 * 2 ^ 455 : Nat) : Int) < (7603666250756859797879558708865778685727178805352182824938084068992499300147527770164806025395503081402622806475691862507270616937740193700276570525454177 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3563375248099825914694615553433646103581176743782391373741791546799420710508606899233858392948321493012189787445573088314241553228056719836985794968420351 rfl
  have hInt17 : (7603666250756859797879558708865778685727178805352182824938084068992499300147527770164806025395503081402622806475691862507270616937740193700276570525454177 : Int) * 1099511627776 ≤ (1317858302474 : Int) * ((68187713623046875 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2780493012048598484020796099885729409881391284677476950248265733646832841750664526281603048217949861674641303234118284030451319873255280163014205031579648 rfl
  have hBridge18 : (rup q11EdgeS004G030082F00AtanPositive.hi) = N3.frac (1317858302474) 1099511627776 := root129_rup_cert (1317858302474 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G030082F00AtanValue.lo = N3.frac (164732287809) (137438953472) := rfl
  have hBridge20 : q11EdgeS004G030082F00AtanValue.hi = N3.frac (658929151237) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1317858302472 : Int) * 137438953472 = (164732287809 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G030082F00AtanPositive.lo) = q11EdgeS004G030082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1317858302474 : Int) * 549755813888 = (658929151237 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G030082F00AtanPositive.hi) = q11EdgeS004G030082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G030082F00 : EV := ⟨⟨((1057609101661 : Rat) / 1099511627776), ((264402275417 : Rat) / 274877906944)⟩, ⟨((257489007287 : Rat) / 274877906944), ((2059912058299 : Rat) / 2199023255552)⟩, ⟨((164732287809 : Rat) / 137438953472), ((658929151237 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G030082F00AtU_exact : edge q11EdgeS004G030082F00U q11EdgeS004G030082Y = q11EdgeS004G030082F00 := by
  refine q11Edge082_exact q11EdgeS004G030082F00U q11EdgeS004G030082Y q11EdgeS004G030082F00LogArgument q11EdgeS004G030082F00AtanArgument q11EdgeS004G030082F00LogValue q11EdgeS004G030082F00AtanValue q11EdgeS004G030082F00
    q11EdgeS004G030082F00LogArgument_exact q11EdgeS004G030082F00AtanArgument_exact q11EdgeS004G030082F00LogValue_exact q11EdgeS004G030082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082F00U = N3.frac (14988829692241126606149) (6305973962953478005000) := rfl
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
  have hInt18 : (0 : Int) * 6305973962953478005000 ≤ (14988829692241126606149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14988829692241126606149 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G030082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1261194792590695601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1261194792590695600 rfl
  have hInt22 : (0 : Int) * 1261194792590695601 ≤ (1170355335710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1170355335710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G030082F00LogValue.lo = N3.frac (257489007287) (137438953472) := rfl
  have hBridge25 : q11EdgeS004G030082F00LogValue.hi = N3.frac (2059912058299) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (257489007287 : Int) * (274877906944 : Int) = (257489007287 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F00LogValue.lo) = N3.frac (257489007287) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2059912058299 : Int) * (2199023255552 : Int) = (2059912058299 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F00LogValue.hi) = N3.frac (2059912058299) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G030082F00AtanValue.lo = N3.frac (164732287809) (137438953472) := rfl
  have hBridge37 : q11EdgeS004G030082F00AtanValue.hi = N3.frac (658929151237) (549755813888) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((257489007287 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-17388899657 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F00LogValue.lo) - (1 : Rat)) = N3.frac (-17388899657) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1733372924180013030459540766720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14988829692241126606149 : Int) * (-17388899657 : Int) * (1733372924180013030459540766720000 : Int) = (-260639255494243142002957920190893 : Int) * 6305973962953478005000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS004G030082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F00LogValue.lo) - (1 : Rat))) = N3.frac (-260639255494243142002957920190893) (1733372924180013030459540766720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1354197597015635180046516224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1170355335710000000 : Int) * (164732287809 : Int) * (1354197597015635180046516224 : Int) = (1506213375007644807495234375 : Int) * 1261194792590695601 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS004G030082Y * q11EdgeS004G030082F00AtanValue.lo) = N3.frac (1506213375007644807495234375) (1354197597015635180046516224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1733372924180013030459540766720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1354197597015635180046516224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1733372924180013030459540766720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-260639255494243142002957920190893 : Int) * 1354197597015635180046516224 + (1506213375007644807495234375 : Int) * 1733372924180013030459540766720000) * (1733372924180013030459540766720000 : Int) = (1667313864515542211590942079809107 : Int) * 1733372924180013030459540766720000 * 1354197597015635180046516224 := rfl
  have hBridge57 : ((q11EdgeS004G030082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082F00AtanValue.lo)) = N3.frac (1667313864515542211590942079809107) (1733372924180013030459540766720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2059912058299 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-139111197253 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F00LogValue.hi) - (1 : Rat)) = N3.frac (-139111197253) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (13866983393440104243676326133760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14988829692241126606149 : Int) * (-139111197253 : Int) * (13866983393440104243676326133760000 : Int) = (-2085114043908978646946939981708697 : Int) * 6305973962953478005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G030082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F00LogValue.hi) - (1 : Rat))) = N3.frac (-2085114043908978646946939981708697) (13866983393440104243676326133760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (5416790388062540720186064896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1170355335710000000 : Int) * (658929151237 : Int) * (5416790388062540720186064896 : Int) = (6024853500039722631041171875 : Int) * 1261194792590695601 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G030082Y * q11EdgeS004G030082F00AtanValue.hi) = N3.frac (6024853500039722631041171875) (5416790388062540720186064896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (13866983393440104243676326133760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (5416790388062540720186064896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (13866983393440104243676326133760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2085114043908978646946939981708697 : Int) * 5416790388062540720186064896 + (6024853500039722631041171875 : Int) * 13866983393440104243676326133760000) * (13866983393440104243676326133760000 : Int) = (13338510916192711288518460018291303 : Int) * 13866983393440104243676326133760000 * 5416790388062540720186064896 := rfl
  have hBridge77 : ((q11EdgeS004G030082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082F00AtanValue.hi)) = N3.frac (13338510916192711288518460018291303) (13866983393440104243676326133760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1733372924180013030459540766720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1057609101661 : Int) * 1733372924180013030459540766720000 ≤ (1667313864515542211590942079809107 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1452696522006600530899775397036032 rfl
  have hInt80 : (1667313864515542211590942079809107 : Int) * 1099511627776 < ((1057609101661 : Int)+1) * 1733372924180013030459540766720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280676402173412499559765369683967 rfl
  have hBridge81 : (rdn ((q11EdgeS004G030082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082F00AtanValue.lo))) = N3.frac (1057609101661) 1099511627776 := root129_rdn_cert (1057609101661 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (13866983393440104243676326133760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1057609101668 : Int)-1) * 13866983393440104243676326133760000 < (13338510916192711288518460018291303 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3597235420388606295416414696112127 rfl
  have hInt84 : (13338510916192711288518460018291303 : Int) * 1099511627776 ≤ (1057609101668 : Int) * 13866983393440104243676326133760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10269747973051497948259911437647872 rfl
  have hBridge85 : (rup ((q11EdgeS004G030082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082F00AtanValue.hi))) = N3.frac (1057609101668) 1099511627776 := root129_rup_cert (1057609101668 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G030082F00.g.lo = N3.frac (1057609101661) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1057609101661 : Int) * 1099511627776 = (1057609101661 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G030082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082F00AtanValue.lo))) = q11EdgeS004G030082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G030082F00.g.hi = N3.frac (264402275417) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1057609101668 : Int) * 274877906944 = (264402275417 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G030082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082F00AtanValue.hi))) = q11EdgeS004G030082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G030082F00.l.lo = N3.frac (257489007287) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (257489007287 : Int) * 274877906944 = (257489007287 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F00LogValue.lo) = q11EdgeS004G030082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G030082F00.l.hi = N3.frac (2059912058299) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2059912058299 : Int) * 2199023255552 = (2059912058299 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F00LogValue.hi) = q11EdgeS004G030082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G030082F00.a.lo = N3.frac (164732287809) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (164732287809 : Int) * 137438953472 = (164732287809 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS004G030082F00AtanValue.lo = q11EdgeS004G030082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G030082F00.a.hi = N3.frac (658929151237) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (658929151237 : Int) * 549755813888 = (658929151237 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G030082F00AtanValue.hi = q11EdgeS004G030082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G030082F00_exact : edge (q11EdgeS004G030082X + frequencyEdge 0) q11EdgeS004G030082Y = q11EdgeS004G030082F00 := by
  rw [q11EdgeS004G030082F00U_exact]
  exact q11EdgeS004G030082F00AtU_exact

end Li2Lean.P0.Q11Data
end
