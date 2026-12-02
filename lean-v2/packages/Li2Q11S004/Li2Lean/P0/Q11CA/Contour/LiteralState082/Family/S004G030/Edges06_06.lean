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
def q11EdgeS004G030082P06U : Rat := ((5529868747810909598649 : Rat) / 6305973962953478005000)
def q11EdgeS004G030082P06LogArgument : Rat := ((64822738663637467332182911422787082262625201 : Rat) / 39765307621447192390648531926018780025000000)
def q11EdgeS004G030082P06AtanArgument : Rat := ((5529868747810909598649 : Rat) / 5851776678550000000000)
theorem q11EdgeS004G030082P06U_exact : q11EdgeS004G030082X - pinnedEdge 6 = q11EdgeS004G030082P06U := by
  have hBridge1 : q11EdgeS004G030082X = N3.frac (11835842710764387603649) (6305973962953478005000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11835842710764387603649 : Int) * 32 - (32 : Int) * 6305973962953478005000) * (6305973962953478005000 : Int) = (5529868747810909598649 : Int) * 6305973962953478005000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G030082X - pinnedEdge 6) = N3.frac (5529868747810909598649) (6305973962953478005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G030082P06U = N3.frac (5529868747810909598649) (6305973962953478005000) := rfl
  have hInt9 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5529868747810909598649 : Int) * 6305973962953478005000 = (5529868747810909598649 : Int) * 6305973962953478005000 := rfl
  have hBridge12 : (q11EdgeS004G030082X - pinnedEdge 6) = q11EdgeS004G030082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G030082P06LogArgument_exact : q11EdgeS004G030082P06U ^ 2 + q11EdgeS004G030082Y ^ 2 = q11EdgeS004G030082P06LogArgument := by
  have hBridge1 : q11EdgeS004G030082P06U = N3.frac (5529868747810909598649) (6305973962953478005000) := rfl
  have hInt2 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5529868747810909598649 : Int) * (5529868747810909598649 : Int) * (39765307621447192390648531926018780025000000 : Int) = (30579448368015797302080411422787082262625201 : Int) * 6305973962953478005000 * 6305973962953478005000 := rfl
  have hBridge6 : (q11EdgeS004G030082P06U * q11EdgeS004G030082P06U) = N3.frac (30579448368015797302080411422787082262625201) (39765307621447192390648531926018780025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P06U ^ 2) = (q11EdgeS004G030082P06U * q11EdgeS004G030082P06U) := pow_two q11EdgeS004G030082P06U
  have hBridge8 : (q11EdgeS004G030082P06U ^ 2) = N3.frac (30579448368015797302080411422787082262625201) (39765307621447192390648531926018780025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((30579448368015797302080411422787082262625201 : Int) * 1590612304857887695625941277040751201 + (1369731611824866801204100000000000000 : Int) * 39765307621447192390648531926018780025000000) * (39765307621447192390648531926018780025000000 : Int) = (64822738663637467332182911422787082262625201 : Int) * 39765307621447192390648531926018780025000000 * 1590612304857887695625941277040751201 := rfl
  have hBridge21 : ((q11EdgeS004G030082P06U ^ 2) + (q11EdgeS004G030082Y ^ 2)) = N3.frac (64822738663637467332182911422787082262625201) (39765307621447192390648531926018780025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G030082P06LogArgument = N3.frac (64822738663637467332182911422787082262625201) (39765307621447192390648531926018780025000000) := rfl
  have hInt23 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (64822738663637467332182911422787082262625201 : Int) * 39765307621447192390648531926018780025000000 = (64822738663637467332182911422787082262625201 : Int) * 39765307621447192390648531926018780025000000 := rfl
  have hBridge26 : ((q11EdgeS004G030082P06U ^ 2) + (q11EdgeS004G030082Y ^ 2)) = q11EdgeS004G030082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G030082P06AtanArgument_exact : q11EdgeS004G030082P06U / q11EdgeS004G030082Y = q11EdgeS004G030082P06AtanArgument := by
  have hBridge1 : q11EdgeS004G030082P06U = N3.frac (5529868747810909598649) (6305973962953478005000) := rfl
  have hBridge2 : q11EdgeS004G030082Y = N3.frac (1170355335710000000) (1261194792590695601) := rfl
  have hInt3 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1170355335710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5529868747810909598649 : Int) * 1261194792590695601 * (5851776678550000000000 : Int) = (5529868747810909598649 : Int) * 6305973962953478005000 * (1170355335710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G030082P06U / q11EdgeS004G030082Y) = N3.frac (5529868747810909598649) (5851776678550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G030082P06AtanArgument = N3.frac (5529868747810909598649) (5851776678550000000000) := rfl
  have hInt10 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5529868747810909598649 : Int) * 5851776678550000000000 = (5529868747810909598649 : Int) * 5851776678550000000000 := rfl
  have hBridge13 : (q11EdgeS004G030082P06U / q11EdgeS004G030082Y) = q11EdgeS004G030082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G030082P06LogK : Int := 1
def q11EdgeS004G030082P06LogDown : Rat := ((896175072797 : Rat) / 1099511627776)
def q11EdgeS004G030082P06LogUp : Rat := ((448087536399 : Rat) / 549755813888)
def q11EdgeS004G030082P06LogY : Rat := ((-203336554979 : Rat) / 1995686700573)
theorem q11EdgeS004G030082P06LogK_exact : logRed q11EdgeS004G030082P06LogArgument = q11EdgeS004G030082P06LogK := by
  have hBridge1 : q11EdgeS004G030082P06LogArgument = N3.frac (64822738663637467332182911422787082262625201) (39765307621447192390648531926018780025000000) := rfl
  have hInt2 : (39765307621447192390648531926018780025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5810594119808583091388418025241368779414801 : Int) * 64822738663637467332182911422787082262625201 + (-9472040998512775785044600791670997612873551 : Int) * 39765307621447192390648531926018780025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G030082P06LogArgument.num = (64822738663637467332182911422787082262625201 : Int) ∧ q11EdgeS004G030082P06LogArgument.den = (39765307621447192390648531926018780025000000 : Nat) := N3.canonical hInt2 (5810594119808583091388418025241368779414801) (-9472040998512775785044600791670997612873551) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 64822738663637467332182911422787082262625201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (64822738663637467332182911422787082262625201 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 64822738663637467332182911422787082262625201 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 39765307621447192390648531926018780025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (39765307621447192390648531926018780025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 39765307621447192390648531926018780025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (79530615242894384781297063852037560050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (64822738663637467332182911422787082262625201 : Int) * 1 * (79530615242894384781297063852037560050000000 : Int) = (64822738663637467332182911422787082262625201 : Int) * 39765307621447192390648531926018780025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G030082P06LogArgument / pow2z (1 : Int)) = N3.frac (64822738663637467332182911422787082262625201) (79530615242894384781297063852037560050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (79530615242894384781297063852037560050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79530615242894384781297063852037560049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (64822738663637467332182911422787082262625201 : Int) * 3 ≤ (4 : Int) * 79530615242894384781297063852037560050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123654244980665137128639521139788993412124397 rfl
  have hBridge42 : (q11EdgeS004G030082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (79530615242894384781297063852037560050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79530615242894384781297063852037560049999999 rfl
  have hInt45 : (2 : Int) * 79530615242894384781297063852037560050000000 ≤ (64822738663637467332182911422787082262625201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35406985505123632433954606564286126687875603 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G030082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G030082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G030082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 64822738663637467332182911422787082262625201 : Int) - (Nat.log2 39765307621447192390648531926018780025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G030082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G030082P06LogDown_exact : rdn (q11EdgeS004G030082P06LogArgument / pow2z q11EdgeS004G030082P06LogK) = q11EdgeS004G030082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G030082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G030082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G030082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P06LogArgument = N3.frac (64822738663637467332182911422787082262625201) (39765307621447192390648531926018780025000000) := rfl
  have hInt10 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79530615242894384781297063852037560050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (64822738663637467332182911422787082262625201 : Int) * 1 * (79530615242894384781297063852037560050000000 : Int) = (64822738663637467332182911422787082262625201 : Int) * 39765307621447192390648531926018780025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P06LogArgument / pow2z q11EdgeS004G030082P06LogK) = N3.frac (64822738663637467332182911422787082262625201) (79530615242894384781297063852037560050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (79530615242894384781297063852037560050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (896175072797 : Int) * 79530615242894384781297063852037560050000000 ≤ (64822738663637467332182911422787082262625201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63209529189031928157331342657642918659182976 rfl
  have hInt18 : (64822738663637467332182911422787082262625201 : Int) * 1099511627776 < ((896175072797 : Int)+1) * 79530615242894384781297063852037560050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16321086053862456623965721194394641390817023 rfl
  have hBridge19 : (rdn (q11EdgeS004G030082P06LogArgument / pow2z q11EdgeS004G030082P06LogK)) = N3.frac (896175072797) 1099511627776 := root129_rdn_cert (896175072797 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G030082P06LogDown = N3.frac (896175072797) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (896175072797 : Int) * 1099511627776 = (896175072797 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G030082P06LogArgument / pow2z q11EdgeS004G030082P06LogK)) = q11EdgeS004G030082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G030082P06LogUp_exact : rup (q11EdgeS004G030082P06LogArgument / pow2z q11EdgeS004G030082P06LogK) = q11EdgeS004G030082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G030082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G030082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G030082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P06LogArgument = N3.frac (64822738663637467332182911422787082262625201) (39765307621447192390648531926018780025000000) := rfl
  have hInt10 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79530615242894384781297063852037560050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (64822738663637467332182911422787082262625201 : Int) * 1 * (79530615242894384781297063852037560050000000 : Int) = (64822738663637467332182911422787082262625201 : Int) * 39765307621447192390648531926018780025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P06LogArgument / pow2z q11EdgeS004G030082P06LogK) = N3.frac (64822738663637467332182911422787082262625201) (79530615242894384781297063852037560050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (79530615242894384781297063852037560050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((896175072798 : Int)-1) * 79530615242894384781297063852037560050000000 < (64822738663637467332182911422787082262625201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63209529189031928157331342657642918659182975 rfl
  have hInt18 : (64822738663637467332182911422787082262625201 : Int) * 1099511627776 ≤ (896175072798 : Int) * 79530615242894384781297063852037560050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16321086053862456623965721194394641390817024 rfl
  have hBridge19 : (rup (q11EdgeS004G030082P06LogArgument / pow2z q11EdgeS004G030082P06LogK)) = N3.frac (896175072798) 1099511627776 := root129_rup_cert (896175072798 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G030082P06LogUp = N3.frac (448087536399) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (896175072798 : Int) * 549755813888 = (448087536399 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G030082P06LogArgument / pow2z q11EdgeS004G030082P06LogK)) = q11EdgeS004G030082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G030082P06LogY_exact : logCoordinate q11EdgeS004G030082P06LogDown = q11EdgeS004G030082P06LogY := by
  have hBridge1 : q11EdgeS004G030082P06LogDown = N3.frac (896175072797) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((896175072797 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-203336554979 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G030082P06LogDown - (1 : Rat)) = N3.frac (-203336554979) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((896175072797 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1995686700573 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G030082P06LogDown + (1 : Rat)) = N3.frac (1995686700573) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1995686700573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1995686700573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-203336554979 : Int) * 1099511627776 * (1995686700573 : Int) = (-203336554979 : Int) * 1099511627776 * (1995686700573 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G030082P06LogDown - (1 : Rat)) / (q11EdgeS004G030082P06LogDown + (1 : Rat))) = N3.frac (-203336554979) (1995686700573) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G030082P06LogDown = ((q11EdgeS004G030082P06LogDown - (1 : Rat)) / (q11EdgeS004G030082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G030082P06LogDown = N3.frac (-203336554979) (1995686700573) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G030082P06LogY = N3.frac (-203336554979) (1995686700573) := rfl
  have hInt23 : (1995686700573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1995686700573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-203336554979 : Int) * 1995686700573 = (-203336554979 : Int) * 1995686700573 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G030082P06LogDown = q11EdgeS004G030082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G030082P06LogH0 : Rat := ((43018125613322217547341175139892967113124041593746377640717183457356404284125478298841898334245062612256612494234019107012492 : Rat) / 42868851812888806669589143462985170744912054549589635529830510178403517486315145436703980739696624741535292231927413029829985)
def q11EdgeS004G030082P06LogH1 : Rat := ((3610377943540706360786552958141595850796876340726614914681425974710442962348856265376568098649436627 : Rat) / 10763589474595558960636580043229061381425290004108596888824189583676269283303269773283062996681733465)
def q11EdgeS004G030082P06LogH2 : Rat := ((544548903873091355954766400411859773757054143329821761290720539688431888992 : Rat) / 2702541670192150187060714988873008075204043414194107755276274805804841309585)
def q11EdgeS004G030082P06LogH3 : Rat := ((19545270728073484351052875057444769887584861576815 : Rat) / 135711818002040881785486330175004678923884795109173)
def q11EdgeS004G030082P06LogH4 : Rat := ((545463348970369969765748 : Rat) / 4867824386142601838201291)
def q11EdgeS004G030082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G030082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G030082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G030082P06LogP1 : Rat := ((41345754590727889690441 : Rat) / 3982765406843946958528329)
def q11EdgeS004G030082P06LogP2 : Rat := ((1709471422676696365119659133149830294806774481 : Rat) / 15862420285952830338563337293182365069025495532241)
def q11EdgeS004G030082P06LogP3 : Rat := ((70679385921853155448852338888496515665580117535459204636884788436121 : Rat) / 63176298783712601775445285454174214745029586305836285188276553901931355289)
def q11EdgeS004G030082P06LogP4 : Rat := ((2922292544948288279544587767568014492141432604408178116704798321087854898010739891192819361 : Rat) / 251616377328207871807088884127432603721630155940200966232253782475549152077219293401422251870482081)
def q11EdgeS004G030082P06LogP5 : Rat := ((120824390405745578062544294434733626788235193360982913807897904040519516463597505949659374756200328296920321428201 : Rat) / 1002129003418179896172213743290562432997944132328069401996037900274367941238535867351521627681219799152773065161939525372649)
def q11EdgeS004G030082P06LogP6 : Rat := ((4995575594290254024681804747906949272219971222585578575440696775733810333722353623490188394413617072662584529363744756690605444897526641 : Rat) / 3991244728008926366447163054733635863568037349573574387432521553593822437956706343772886817841396822562668786151101510392585776342647287452348273521)
theorem q11EdgeS004G030082P06LogH6_exact : hsum (q11EdgeS004G030082P06LogY ^ 2) 6 0 = q11EdgeS004G030082P06LogH6 := by
  have hBridge1 : q11EdgeS004G030082P06LogY = N3.frac (-203336554979) (1995686700573) := rfl
  have hInt2 : (1995686700573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1995686700573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3982765406843946958528329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-203336554979 : Int) * (-203336554979 : Int) * (3982765406843946958528329 : Int) = (41345754590727889690441 : Int) * 1995686700573 * 1995686700573 := rfl
  have hBridge6 : (q11EdgeS004G030082P06LogY * q11EdgeS004G030082P06LogY) = N3.frac (41345754590727889690441) (3982765406843946958528329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P06LogY ^ 2) = (q11EdgeS004G030082P06LogY * q11EdgeS004G030082P06LogY) := pow_two q11EdgeS004G030082P06LogY
  have hBridge8 : (q11EdgeS004G030082P06LogY ^ 2) = N3.frac (41345754590727889690441) (3982765406843946958528329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G030082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G030082P06LogH5_exact : hsum (q11EdgeS004G030082P06LogY ^ 2) 5 1 = q11EdgeS004G030082P06LogH5 := by
  have hBridge1 : q11EdgeS004G030082P06LogY = N3.frac (-203336554979) (1995686700573) := rfl
  have hInt2 : (1995686700573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1995686700573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3982765406843946958528329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-203336554979 : Int) * (-203336554979 : Int) * (3982765406843946958528329 : Int) = (41345754590727889690441 : Int) * 1995686700573 * 1995686700573 := rfl
  have hBridge6 : (q11EdgeS004G030082P06LogY * q11EdgeS004G030082P06LogY) = N3.frac (41345754590727889690441) (3982765406843946958528329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P06LogY ^ 2) = (q11EdgeS004G030082P06LogY * q11EdgeS004G030082P06LogY) := pow_two q11EdgeS004G030082P06LogY
  have hBridge8 : (q11EdgeS004G030082P06LogY ^ 2) = N3.frac (41345754590727889690441) (3982765406843946958528329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3982765406843946958528329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (41345754590727889690441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3982765406843946958528329 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G030082P06LogY ^ 2) * q11EdgeS004G030082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G030082P06LogY ^ 2) * q11EdgeS004G030082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G030082P06LogY ^ 2) * q11EdgeS004G030082P06LogH6)) = q11EdgeS004G030082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082P06LogY ^ 2) 5 0 q11EdgeS004G030082P06LogH6 q11EdgeS004G030082P06LogH5 q11EdgeS004G030082P06LogH6_exact hBridge32
theorem q11EdgeS004G030082P06LogH4_exact : hsum (q11EdgeS004G030082P06LogY ^ 2) 4 2 = q11EdgeS004G030082P06LogH4 := by
  have hBridge1 : q11EdgeS004G030082P06LogY = N3.frac (-203336554979) (1995686700573) := rfl
  have hInt2 : (1995686700573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1995686700573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3982765406843946958528329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-203336554979 : Int) * (-203336554979 : Int) * (3982765406843946958528329 : Int) = (41345754590727889690441 : Int) * 1995686700573 * 1995686700573 := rfl
  have hBridge6 : (q11EdgeS004G030082P06LogY * q11EdgeS004G030082P06LogY) = N3.frac (41345754590727889690441) (3982765406843946958528329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P06LogY ^ 2) = (q11EdgeS004G030082P06LogY * q11EdgeS004G030082P06LogY) := pow_two q11EdgeS004G030082P06LogY
  have hBridge8 : (q11EdgeS004G030082P06LogY ^ 2) = N3.frac (41345754590727889690441) (3982765406843946958528329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P06LogH4 = N3.frac (545463348970369969765748) (4867824386142601838201291) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3982765406843946958528329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43810419475283416543811619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (41345754590727889690441 : Int) * (1 : Int) * (43810419475283416543811619 : Int) = (41345754590727889690441 : Int) * 3982765406843946958528329 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G030082P06LogY ^ 2) * q11EdgeS004G030082P06LogH5) = N3.frac (41345754590727889690441) (43810419475283416543811619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43810419475283416543811619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4867824386142601838201291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43810419475283416543811619 + (41345754590727889690441 : Int) * 9) * (4867824386142601838201291 : Int) = (545463348970369969765748 : Int) * 9 * 43810419475283416543811619 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G030082P06LogY ^ 2) * q11EdgeS004G030082P06LogH5)) = N3.frac (545463348970369969765748) (4867824386142601838201291) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4867824386142601838201291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4867824386142601838201291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (545463348970369969765748 : Int) * 4867824386142601838201291 = (545463348970369969765748 : Int) * 4867824386142601838201291 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G030082P06LogY ^ 2) * q11EdgeS004G030082P06LogH5)) = q11EdgeS004G030082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082P06LogY ^ 2) 4 1 q11EdgeS004G030082P06LogH5 q11EdgeS004G030082P06LogH4 q11EdgeS004G030082P06LogH5_exact hBridge32
theorem q11EdgeS004G030082P06LogH3_exact : hsum (q11EdgeS004G030082P06LogY ^ 2) 3 3 = q11EdgeS004G030082P06LogH3 := by
  have hBridge1 : q11EdgeS004G030082P06LogY = N3.frac (-203336554979) (1995686700573) := rfl
  have hInt2 : (1995686700573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1995686700573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3982765406843946958528329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-203336554979 : Int) * (-203336554979 : Int) * (3982765406843946958528329 : Int) = (41345754590727889690441 : Int) * 1995686700573 * 1995686700573 := rfl
  have hBridge6 : (q11EdgeS004G030082P06LogY * q11EdgeS004G030082P06LogY) = N3.frac (41345754590727889690441) (3982765406843946958528329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P06LogY ^ 2) = (q11EdgeS004G030082P06LogY * q11EdgeS004G030082P06LogY) := pow_two q11EdgeS004G030082P06LogY
  have hBridge8 : (q11EdgeS004G030082P06LogY ^ 2) = N3.frac (41345754590727889690441) (3982765406843946958528329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P06LogH3 = N3.frac (19545270728073484351052875057444769887584861576815) (135711818002040881785486330175004678923884795109173) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082P06LogH4 = N3.frac (545463348970369969765748) (4867824386142601838201291) := rfl
  have hInt19 : (3982765406843946958528329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4867824386142601838201291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19387402571720125969355190025000668417697827872739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (41345754590727889690441 : Int) * (545463348970369969765748 : Int) * (19387402571720125969355190025000668417697827872739 : Int) = (22552593764765483099669290349157352841004814868 : Int) * 3982765406843946958528329 * 4867824386142601838201291 := rfl
  have hBridge23 : ((q11EdgeS004G030082P06LogY ^ 2) * q11EdgeS004G030082P06LogH4) = N3.frac (22552593764765483099669290349157352841004814868) (19387402571720125969355190025000668417697827872739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19387402571720125969355190025000668417697827872739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (135711818002040881785486330175004678923884795109173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19387402571720125969355190025000668417697827872739 + (22552593764765483099669290349157352841004814868 : Int) * 7) * (135711818002040881785486330175004678923884795109173 : Int) = (19545270728073484351052875057444769887584861576815 : Int) * 7 * 19387402571720125969355190025000668417697827872739 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G030082P06LogY ^ 2) * q11EdgeS004G030082P06LogH4)) = N3.frac (19545270728073484351052875057444769887584861576815) (135711818002040881785486330175004678923884795109173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (135711818002040881785486330175004678923884795109173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (135711818002040881785486330175004678923884795109173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19545270728073484351052875057444769887584861576815 : Int) * 135711818002040881785486330175004678923884795109173 = (19545270728073484351052875057444769887584861576815 : Int) * 135711818002040881785486330175004678923884795109173 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G030082P06LogY ^ 2) * q11EdgeS004G030082P06LogH4)) = q11EdgeS004G030082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082P06LogY ^ 2) 3 2 q11EdgeS004G030082P06LogH4 q11EdgeS004G030082P06LogH3 q11EdgeS004G030082P06LogH4_exact hBridge32
theorem q11EdgeS004G030082P06LogH2_exact : hsum (q11EdgeS004G030082P06LogY ^ 2) 2 4 = q11EdgeS004G030082P06LogH2 := by
  have hBridge1 : q11EdgeS004G030082P06LogY = N3.frac (-203336554979) (1995686700573) := rfl
  have hInt2 : (1995686700573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1995686700573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3982765406843946958528329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-203336554979 : Int) * (-203336554979 : Int) * (3982765406843946958528329 : Int) = (41345754590727889690441 : Int) * 1995686700573 * 1995686700573 := rfl
  have hBridge6 : (q11EdgeS004G030082P06LogY * q11EdgeS004G030082P06LogY) = N3.frac (41345754590727889690441) (3982765406843946958528329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P06LogY ^ 2) = (q11EdgeS004G030082P06LogY * q11EdgeS004G030082P06LogY) := pow_two q11EdgeS004G030082P06LogY
  have hBridge8 : (q11EdgeS004G030082P06LogY ^ 2) = N3.frac (41345754590727889690441) (3982765406843946958528329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P06LogH2 = N3.frac (544548903873091355954766400411859773757054143329821761290720539688431888992) (2702541670192150187060714988873008075204043414194107755276274805804841309585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082P06LogH3 = N3.frac (19545270728073484351052875057444769887584861576815) (135711818002040881785486330175004678923884795109173) := rfl
  have hInt19 : (3982765406843946958528329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (135711818002040881785486330175004678923884795109173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (540508334038430037412142997774601615040808682838821551055254961160968261917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (41345754590727889690441 : Int) * (19545270728073484351052875057444769887584861576815 : Int) * (540508334038430037412142997774601615040808682838821551055254961160968261917 : Int) = (808113966932263708524680527451631743249092098200042047093115705492725415 : Int) * 3982765406843946958528329 * 135711818002040881785486330175004678923884795109173 := rfl
  have hBridge23 : ((q11EdgeS004G030082P06LogY ^ 2) * q11EdgeS004G030082P06LogH3) = N3.frac (808113966932263708524680527451631743249092098200042047093115705492725415) (540508334038430037412142997774601615040808682838821551055254961160968261917) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (540508334038430037412142997774601615040808682838821551055254961160968261917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2702541670192150187060714988873008075204043414194107755276274805804841309585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 540508334038430037412142997774601615040808682838821551055254961160968261917 + (808113966932263708524680527451631743249092098200042047093115705492725415 : Int) * 5) * (2702541670192150187060714988873008075204043414194107755276274805804841309585 : Int) = (544548903873091355954766400411859773757054143329821761290720539688431888992 : Int) * 5 * 540508334038430037412142997774601615040808682838821551055254961160968261917 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G030082P06LogY ^ 2) * q11EdgeS004G030082P06LogH3)) = N3.frac (544548903873091355954766400411859773757054143329821761290720539688431888992) (2702541670192150187060714988873008075204043414194107755276274805804841309585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2702541670192150187060714988873008075204043414194107755276274805804841309585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2702541670192150187060714988873008075204043414194107755276274805804841309585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (544548903873091355954766400411859773757054143329821761290720539688431888992 : Int) * 2702541670192150187060714988873008075204043414194107755276274805804841309585 = (544548903873091355954766400411859773757054143329821761290720539688431888992 : Int) * 2702541670192150187060714988873008075204043414194107755276274805804841309585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G030082P06LogY ^ 2) * q11EdgeS004G030082P06LogH3)) = q11EdgeS004G030082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082P06LogY ^ 2) 2 3 q11EdgeS004G030082P06LogH3 q11EdgeS004G030082P06LogH2 q11EdgeS004G030082P06LogH3_exact hBridge32
theorem q11EdgeS004G030082P06LogH1_exact : hsum (q11EdgeS004G030082P06LogY ^ 2) 1 5 = q11EdgeS004G030082P06LogH1 := by
  have hBridge1 : q11EdgeS004G030082P06LogY = N3.frac (-203336554979) (1995686700573) := rfl
  have hInt2 : (1995686700573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1995686700573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3982765406843946958528329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-203336554979 : Int) * (-203336554979 : Int) * (3982765406843946958528329 : Int) = (41345754590727889690441 : Int) * 1995686700573 * 1995686700573 := rfl
  have hBridge6 : (q11EdgeS004G030082P06LogY * q11EdgeS004G030082P06LogY) = N3.frac (41345754590727889690441) (3982765406843946958528329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P06LogY ^ 2) = (q11EdgeS004G030082P06LogY * q11EdgeS004G030082P06LogY) := pow_two q11EdgeS004G030082P06LogY
  have hBridge8 : (q11EdgeS004G030082P06LogY ^ 2) = N3.frac (41345754590727889690441) (3982765406843946958528329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P06LogH1 = N3.frac (3610377943540706360786552958141595850796876340726614914681425974710442962348856265376568098649436627) (10763589474595558960636580043229061381425290004108596888824189583676269283303269773283062996681733465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082P06LogH2 = N3.frac (544548903873091355954766400411859773757054143329821761290720539688431888992) (2702541670192150187060714988873008075204043414194107755276274805804841309585) := rfl
  have hInt19 : (3982765406843946958528329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2702541670192150187060714988873008075204043414194107755276274805804841309585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10763589474595558960636580043229061381425290004108596888824189583676269283303269773283062996681733465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (41345754590727889690441 : Int) * (544548903873091355954766400411859773757054143329821761290720539688431888992 : Int) * (10763589474595558960636580043229061381425290004108596888824189583676269283303269773283062996681733465 : Int) = (22514785342186707241026277065242056988446339357082618406696113485019867914433007615547099755525472 : Int) * 3982765406843946958528329 * 2702541670192150187060714988873008075204043414194107755276274805804841309585 := rfl
  have hBridge23 : ((q11EdgeS004G030082P06LogY ^ 2) * q11EdgeS004G030082P06LogH2) = N3.frac (22514785342186707241026277065242056988446339357082618406696113485019867914433007615547099755525472) (10763589474595558960636580043229061381425290004108596888824189583676269283303269773283062996681733465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10763589474595558960636580043229061381425290004108596888824189583676269283303269773283062996681733465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10763589474595558960636580043229061381425290004108596888824189583676269283303269773283062996681733465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10763589474595558960636580043229061381425290004108596888824189583676269283303269773283062996681733465 + (22514785342186707241026277065242056988446339357082618406696113485019867914433007615547099755525472 : Int) * 3) * (10763589474595558960636580043229061381425290004108596888824189583676269283303269773283062996681733465 : Int) = (3610377943540706360786552958141595850796876340726614914681425974710442962348856265376568098649436627 : Int) * 3 * 10763589474595558960636580043229061381425290004108596888824189583676269283303269773283062996681733465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G030082P06LogY ^ 2) * q11EdgeS004G030082P06LogH2)) = N3.frac (3610377943540706360786552958141595850796876340726614914681425974710442962348856265376568098649436627) (10763589474595558960636580043229061381425290004108596888824189583676269283303269773283062996681733465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10763589474595558960636580043229061381425290004108596888824189583676269283303269773283062996681733465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10763589474595558960636580043229061381425290004108596888824189583676269283303269773283062996681733465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3610377943540706360786552958141595850796876340726614914681425974710442962348856265376568098649436627 : Int) * 10763589474595558960636580043229061381425290004108596888824189583676269283303269773283062996681733465 = (3610377943540706360786552958141595850796876340726614914681425974710442962348856265376568098649436627 : Int) * 10763589474595558960636580043229061381425290004108596888824189583676269283303269773283062996681733465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G030082P06LogY ^ 2) * q11EdgeS004G030082P06LogH2)) = q11EdgeS004G030082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082P06LogY ^ 2) 1 4 q11EdgeS004G030082P06LogH2 q11EdgeS004G030082P06LogH1 q11EdgeS004G030082P06LogH2_exact hBridge32
theorem q11EdgeS004G030082P06LogH0_exact : hsum (q11EdgeS004G030082P06LogY ^ 2) 0 6 = q11EdgeS004G030082P06LogH0 := by
  have hBridge1 : q11EdgeS004G030082P06LogY = N3.frac (-203336554979) (1995686700573) := rfl
  have hInt2 : (1995686700573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1995686700573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3982765406843946958528329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-203336554979 : Int) * (-203336554979 : Int) * (3982765406843946958528329 : Int) = (41345754590727889690441 : Int) * 1995686700573 * 1995686700573 := rfl
  have hBridge6 : (q11EdgeS004G030082P06LogY * q11EdgeS004G030082P06LogY) = N3.frac (41345754590727889690441) (3982765406843946958528329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P06LogY ^ 2) = (q11EdgeS004G030082P06LogY * q11EdgeS004G030082P06LogY) := pow_two q11EdgeS004G030082P06LogY
  have hBridge8 : (q11EdgeS004G030082P06LogY ^ 2) = N3.frac (41345754590727889690441) (3982765406843946958528329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P06LogH0 = N3.frac (43018125613322217547341175139892967113124041593746377640717183457356404284125478298841898334245062612256612494234019107012492) (42868851812888806669589143462985170744912054549589635529830510178403517486315145436703980739696624741535292231927413029829985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082P06LogH1 = N3.frac (3610377943540706360786552958141595850796876340726614914681425974710442962348856265376568098649436627) (10763589474595558960636580043229061381425290004108596888824189583676269283303269773283062996681733465) := rfl
  have hInt19 : (3982765406843946958528329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10763589474595558960636580043229061381425290004108596888824189583676269283303269773283062996681733465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42868851812888806669589143462985170744912054549589635529830510178403517486315145436703980739696624741535292231927413029829985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (41345754590727889690441 : Int) * (3610377943540706360786552958141595850796876340726614914681425974710442962348856265376568098649436627 : Int) * (42868851812888806669589143462985170744912054549589635529830510178403517486315145436703980739696624741535292231927413029829985 : Int) = (149273800433410877752031676907796368211987044156742110886673278952886797810332862137917594548437870721320262306606077182507 : Int) * 3982765406843946958528329 * 10763589474595558960636580043229061381425290004108596888824189583676269283303269773283062996681733465 := rfl
  have hBridge23 : ((q11EdgeS004G030082P06LogY ^ 2) * q11EdgeS004G030082P06LogH1) = N3.frac (149273800433410877752031676907796368211987044156742110886673278952886797810332862137917594548437870721320262306606077182507) (42868851812888806669589143462985170744912054549589635529830510178403517486315145436703980739696624741535292231927413029829985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42868851812888806669589143462985170744912054549589635529830510178403517486315145436703980739696624741535292231927413029829985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42868851812888806669589143462985170744912054549589635529830510178403517486315145436703980739696624741535292231927413029829985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42868851812888806669589143462985170744912054549589635529830510178403517486315145436703980739696624741535292231927413029829985 + (149273800433410877752031676907796368211987044156742110886673278952886797810332862137917594548437870721320262306606077182507 : Int) * 1) * (42868851812888806669589143462985170744912054549589635529830510178403517486315145436703980739696624741535292231927413029829985 : Int) = (43018125613322217547341175139892967113124041593746377640717183457356404284125478298841898334245062612256612494234019107012492 : Int) * 1 * 42868851812888806669589143462985170744912054549589635529830510178403517486315145436703980739696624741535292231927413029829985 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G030082P06LogY ^ 2) * q11EdgeS004G030082P06LogH1)) = N3.frac (43018125613322217547341175139892967113124041593746377640717183457356404284125478298841898334245062612256612494234019107012492) (42868851812888806669589143462985170744912054549589635529830510178403517486315145436703980739696624741535292231927413029829985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42868851812888806669589143462985170744912054549589635529830510178403517486315145436703980739696624741535292231927413029829985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42868851812888806669589143462985170744912054549589635529830510178403517486315145436703980739696624741535292231927413029829985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43018125613322217547341175139892967113124041593746377640717183457356404284125478298841898334245062612256612494234019107012492 : Int) * 42868851812888806669589143462985170744912054549589635529830510178403517486315145436703980739696624741535292231927413029829985 = (43018125613322217547341175139892967113124041593746377640717183457356404284125478298841898334245062612256612494234019107012492 : Int) * 42868851812888806669589143462985170744912054549589635529830510178403517486315145436703980739696624741535292231927413029829985 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G030082P06LogY ^ 2) * q11EdgeS004G030082P06LogH1)) = q11EdgeS004G030082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082P06LogY ^ 2) 0 5 q11EdgeS004G030082P06LogH1 q11EdgeS004G030082P06LogH0 q11EdgeS004G030082P06LogH1_exact hBridge32
theorem q11EdgeS004G030082P06LogP0_exact : (q11EdgeS004G030082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G030082P06LogP0 := by
  have hBridge1 : q11EdgeS004G030082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G030082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G030082P06LogP1_exact : (q11EdgeS004G030082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G030082P06LogP1 := by
  have hBridge1 : q11EdgeS004G030082P06LogP1 = N3.frac (41345754590727889690441) (3982765406843946958528329) := rfl
  have hBridge2 : q11EdgeS004G030082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G030082P06LogY = N3.frac (-203336554979) (1995686700573) := rfl
  have hInt4 : (1995686700573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1995686700573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3982765406843946958528329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-203336554979 : Int) * (-203336554979 : Int) * (3982765406843946958528329 : Int) = (41345754590727889690441 : Int) * 1995686700573 * 1995686700573 := rfl
  have hBridge8 : (q11EdgeS004G030082P06LogY * q11EdgeS004G030082P06LogY) = N3.frac (41345754590727889690441) (3982765406843946958528329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P06LogY ^ 2) = (q11EdgeS004G030082P06LogY * q11EdgeS004G030082P06LogY) := pow_two q11EdgeS004G030082P06LogY
  have hBridge10 : (q11EdgeS004G030082P06LogY ^ 2) = N3.frac (41345754590727889690441) (3982765406843946958528329) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3982765406843946958528329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3982765406843946958528329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (41345754590727889690441 : Int) * (3982765406843946958528329 : Int) = (41345754590727889690441 : Int) * 1 * 3982765406843946958528329 := rfl
  have hBridge15 : (q11EdgeS004G030082P06LogP0 * (q11EdgeS004G030082P06LogY ^ 2)) = N3.frac (41345754590727889690441) (3982765406843946958528329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3982765406843946958528329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3982765406843946958528329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41345754590727889690441 : Int) * 3982765406843946958528329 = (41345754590727889690441 : Int) * 3982765406843946958528329 := rfl
  have hBridge19 : (q11EdgeS004G030082P06LogP0 * (q11EdgeS004G030082P06LogY ^ 2)) = q11EdgeS004G030082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P06LogY ^ 2) 0 q11EdgeS004G030082P06LogP0 q11EdgeS004G030082P06LogP1 q11EdgeS004G030082P06LogP0_exact hBridge19
theorem q11EdgeS004G030082P06LogP2_exact : (q11EdgeS004G030082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G030082P06LogP2 := by
  have hBridge1 : q11EdgeS004G030082P06LogP2 = N3.frac (1709471422676696365119659133149830294806774481) (15862420285952830338563337293182365069025495532241) := rfl
  have hBridge2 : q11EdgeS004G030082P06LogP1 = N3.frac (41345754590727889690441) (3982765406843946958528329) := rfl
  have hBridge3 : q11EdgeS004G030082P06LogY = N3.frac (-203336554979) (1995686700573) := rfl
  have hInt4 : (1995686700573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1995686700573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3982765406843946958528329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-203336554979 : Int) * (-203336554979 : Int) * (3982765406843946958528329 : Int) = (41345754590727889690441 : Int) * 1995686700573 * 1995686700573 := rfl
  have hBridge8 : (q11EdgeS004G030082P06LogY * q11EdgeS004G030082P06LogY) = N3.frac (41345754590727889690441) (3982765406843946958528329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P06LogY ^ 2) = (q11EdgeS004G030082P06LogY * q11EdgeS004G030082P06LogY) := pow_two q11EdgeS004G030082P06LogY
  have hBridge10 : (q11EdgeS004G030082P06LogY ^ 2) = N3.frac (41345754590727889690441) (3982765406843946958528329) := hBridge9.trans hBridge8
  have hInt11 : (3982765406843946958528329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3982765406843946958528329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15862420285952830338563337293182365069025495532241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41345754590727889690441 : Int) * (41345754590727889690441 : Int) * (15862420285952830338563337293182365069025495532241 : Int) = (1709471422676696365119659133149830294806774481 : Int) * 3982765406843946958528329 * 3982765406843946958528329 := rfl
  have hBridge15 : (q11EdgeS004G030082P06LogP1 * (q11EdgeS004G030082P06LogY ^ 2)) = N3.frac (1709471422676696365119659133149830294806774481) (15862420285952830338563337293182365069025495532241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15862420285952830338563337293182365069025495532241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15862420285952830338563337293182365069025495532241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1709471422676696365119659133149830294806774481 : Int) * 15862420285952830338563337293182365069025495532241 = (1709471422676696365119659133149830294806774481 : Int) * 15862420285952830338563337293182365069025495532241 := rfl
  have hBridge19 : (q11EdgeS004G030082P06LogP1 * (q11EdgeS004G030082P06LogY ^ 2)) = q11EdgeS004G030082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P06LogY ^ 2) 1 q11EdgeS004G030082P06LogP1 q11EdgeS004G030082P06LogP2 q11EdgeS004G030082P06LogP1_exact hBridge19
theorem q11EdgeS004G030082P06LogP3_exact : (q11EdgeS004G030082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G030082P06LogP3 := by
  have hBridge1 : q11EdgeS004G030082P06LogP3 = N3.frac (70679385921853155448852338888496515665580117535459204636884788436121) (63176298783712601775445285454174214745029586305836285188276553901931355289) := rfl
  have hBridge2 : q11EdgeS004G030082P06LogP2 = N3.frac (1709471422676696365119659133149830294806774481) (15862420285952830338563337293182365069025495532241) := rfl
  have hBridge3 : q11EdgeS004G030082P06LogY = N3.frac (-203336554979) (1995686700573) := rfl
  have hInt4 : (1995686700573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1995686700573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3982765406843946958528329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-203336554979 : Int) * (-203336554979 : Int) * (3982765406843946958528329 : Int) = (41345754590727889690441 : Int) * 1995686700573 * 1995686700573 := rfl
  have hBridge8 : (q11EdgeS004G030082P06LogY * q11EdgeS004G030082P06LogY) = N3.frac (41345754590727889690441) (3982765406843946958528329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P06LogY ^ 2) = (q11EdgeS004G030082P06LogY * q11EdgeS004G030082P06LogY) := pow_two q11EdgeS004G030082P06LogY
  have hBridge10 : (q11EdgeS004G030082P06LogY ^ 2) = N3.frac (41345754590727889690441) (3982765406843946958528329) := hBridge9.trans hBridge8
  have hInt11 : (15862420285952830338563337293182365069025495532241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3982765406843946958528329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (63176298783712601775445285454174214745029586305836285188276553901931355289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1709471422676696365119659133149830294806774481 : Int) * (41345754590727889690441 : Int) * (63176298783712601775445285454174214745029586305836285188276553901931355289 : Int) = (70679385921853155448852338888496515665580117535459204636884788436121 : Int) * 15862420285952830338563337293182365069025495532241 * 3982765406843946958528329 := rfl
  have hBridge15 : (q11EdgeS004G030082P06LogP2 * (q11EdgeS004G030082P06LogY ^ 2)) = N3.frac (70679385921853155448852338888496515665580117535459204636884788436121) (63176298783712601775445285454174214745029586305836285188276553901931355289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (63176298783712601775445285454174214745029586305836285188276553901931355289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (63176298783712601775445285454174214745029586305836285188276553901931355289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (70679385921853155448852338888496515665580117535459204636884788436121 : Int) * 63176298783712601775445285454174214745029586305836285188276553901931355289 = (70679385921853155448852338888496515665580117535459204636884788436121 : Int) * 63176298783712601775445285454174214745029586305836285188276553901931355289 := rfl
  have hBridge19 : (q11EdgeS004G030082P06LogP2 * (q11EdgeS004G030082P06LogY ^ 2)) = q11EdgeS004G030082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P06LogY ^ 2) 2 q11EdgeS004G030082P06LogP2 q11EdgeS004G030082P06LogP3 q11EdgeS004G030082P06LogP2_exact hBridge19
theorem q11EdgeS004G030082P06LogP4_exact : (q11EdgeS004G030082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G030082P06LogP4 := by
  have hBridge1 : q11EdgeS004G030082P06LogP4 = N3.frac (2922292544948288279544587767568014492141432604408178116704798321087854898010739891192819361) (251616377328207871807088884127432603721630155940200966232253782475549152077219293401422251870482081) := rfl
  have hBridge2 : q11EdgeS004G030082P06LogP3 = N3.frac (70679385921853155448852338888496515665580117535459204636884788436121) (63176298783712601775445285454174214745029586305836285188276553901931355289) := rfl
  have hBridge3 : q11EdgeS004G030082P06LogY = N3.frac (-203336554979) (1995686700573) := rfl
  have hInt4 : (1995686700573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1995686700573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3982765406843946958528329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-203336554979 : Int) * (-203336554979 : Int) * (3982765406843946958528329 : Int) = (41345754590727889690441 : Int) * 1995686700573 * 1995686700573 := rfl
  have hBridge8 : (q11EdgeS004G030082P06LogY * q11EdgeS004G030082P06LogY) = N3.frac (41345754590727889690441) (3982765406843946958528329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P06LogY ^ 2) = (q11EdgeS004G030082P06LogY * q11EdgeS004G030082P06LogY) := pow_two q11EdgeS004G030082P06LogY
  have hBridge10 : (q11EdgeS004G030082P06LogY ^ 2) = N3.frac (41345754590727889690441) (3982765406843946958528329) := hBridge9.trans hBridge8
  have hInt11 : (63176298783712601775445285454174214745029586305836285188276553901931355289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3982765406843946958528329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (251616377328207871807088884127432603721630155940200966232253782475549152077219293401422251870482081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (70679385921853155448852338888496515665580117535459204636884788436121 : Int) * (41345754590727889690441 : Int) * (251616377328207871807088884127432603721630155940200966232253782475549152077219293401422251870482081 : Int) = (2922292544948288279544587767568014492141432604408178116704798321087854898010739891192819361 : Int) * 63176298783712601775445285454174214745029586305836285188276553901931355289 * 3982765406843946958528329 := rfl
  have hBridge15 : (q11EdgeS004G030082P06LogP3 * (q11EdgeS004G030082P06LogY ^ 2)) = N3.frac (2922292544948288279544587767568014492141432604408178116704798321087854898010739891192819361) (251616377328207871807088884127432603721630155940200966232253782475549152077219293401422251870482081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (251616377328207871807088884127432603721630155940200966232253782475549152077219293401422251870482081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (251616377328207871807088884127432603721630155940200966232253782475549152077219293401422251870482081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2922292544948288279544587767568014492141432604408178116704798321087854898010739891192819361 : Int) * 251616377328207871807088884127432603721630155940200966232253782475549152077219293401422251870482081 = (2922292544948288279544587767568014492141432604408178116704798321087854898010739891192819361 : Int) * 251616377328207871807088884127432603721630155940200966232253782475549152077219293401422251870482081 := rfl
  have hBridge19 : (q11EdgeS004G030082P06LogP3 * (q11EdgeS004G030082P06LogY ^ 2)) = q11EdgeS004G030082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P06LogY ^ 2) 3 q11EdgeS004G030082P06LogP3 q11EdgeS004G030082P06LogP4 q11EdgeS004G030082P06LogP3_exact hBridge19
theorem q11EdgeS004G030082P06LogP5_exact : (q11EdgeS004G030082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G030082P06LogP5 := by
  have hBridge1 : q11EdgeS004G030082P06LogP5 = N3.frac (120824390405745578062544294434733626788235193360982913807897904040519516463597505949659374756200328296920321428201) (1002129003418179896172213743290562432997944132328069401996037900274367941238535867351521627681219799152773065161939525372649) := rfl
  have hBridge2 : q11EdgeS004G030082P06LogP4 = N3.frac (2922292544948288279544587767568014492141432604408178116704798321087854898010739891192819361) (251616377328207871807088884127432603721630155940200966232253782475549152077219293401422251870482081) := rfl
  have hBridge3 : q11EdgeS004G030082P06LogY = N3.frac (-203336554979) (1995686700573) := rfl
  have hInt4 : (1995686700573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1995686700573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3982765406843946958528329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-203336554979 : Int) * (-203336554979 : Int) * (3982765406843946958528329 : Int) = (41345754590727889690441 : Int) * 1995686700573 * 1995686700573 := rfl
  have hBridge8 : (q11EdgeS004G030082P06LogY * q11EdgeS004G030082P06LogY) = N3.frac (41345754590727889690441) (3982765406843946958528329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P06LogY ^ 2) = (q11EdgeS004G030082P06LogY * q11EdgeS004G030082P06LogY) := pow_two q11EdgeS004G030082P06LogY
  have hBridge10 : (q11EdgeS004G030082P06LogY ^ 2) = N3.frac (41345754590727889690441) (3982765406843946958528329) := hBridge9.trans hBridge8
  have hInt11 : (251616377328207871807088884127432603721630155940200966232253782475549152077219293401422251870482081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3982765406843946958528329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1002129003418179896172213743290562432997944132328069401996037900274367941238535867351521627681219799152773065161939525372649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2922292544948288279544587767568014492141432604408178116704798321087854898010739891192819361 : Int) * (41345754590727889690441 : Int) * (1002129003418179896172213743290562432997944132328069401996037900274367941238535867351521627681219799152773065161939525372649 : Int) = (120824390405745578062544294434733626788235193360982913807897904040519516463597505949659374756200328296920321428201 : Int) * 251616377328207871807088884127432603721630155940200966232253782475549152077219293401422251870482081 * 3982765406843946958528329 := rfl
  have hBridge15 : (q11EdgeS004G030082P06LogP4 * (q11EdgeS004G030082P06LogY ^ 2)) = N3.frac (120824390405745578062544294434733626788235193360982913807897904040519516463597505949659374756200328296920321428201) (1002129003418179896172213743290562432997944132328069401996037900274367941238535867351521627681219799152773065161939525372649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1002129003418179896172213743290562432997944132328069401996037900274367941238535867351521627681219799152773065161939525372649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1002129003418179896172213743290562432997944132328069401996037900274367941238535867351521627681219799152773065161939525372649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (120824390405745578062544294434733626788235193360982913807897904040519516463597505949659374756200328296920321428201 : Int) * 1002129003418179896172213743290562432997944132328069401996037900274367941238535867351521627681219799152773065161939525372649 = (120824390405745578062544294434733626788235193360982913807897904040519516463597505949659374756200328296920321428201 : Int) * 1002129003418179896172213743290562432997944132328069401996037900274367941238535867351521627681219799152773065161939525372649 := rfl
  have hBridge19 : (q11EdgeS004G030082P06LogP4 * (q11EdgeS004G030082P06LogY ^ 2)) = q11EdgeS004G030082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P06LogY ^ 2) 4 q11EdgeS004G030082P06LogP4 q11EdgeS004G030082P06LogP5 q11EdgeS004G030082P06LogP4_exact hBridge19
theorem q11EdgeS004G030082P06LogP6_exact : (q11EdgeS004G030082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G030082P06LogP6 := by
  have hBridge1 : q11EdgeS004G030082P06LogP6 = N3.frac (4995575594290254024681804747906949272219971222585578575440696775733810333722353623490188394413617072662584529363744756690605444897526641) (3991244728008926366447163054733635863568037349573574387432521553593822437956706343772886817841396822562668786151101510392585776342647287452348273521) := rfl
  have hBridge2 : q11EdgeS004G030082P06LogP5 = N3.frac (120824390405745578062544294434733626788235193360982913807897904040519516463597505949659374756200328296920321428201) (1002129003418179896172213743290562432997944132328069401996037900274367941238535867351521627681219799152773065161939525372649) := rfl
  have hBridge3 : q11EdgeS004G030082P06LogY = N3.frac (-203336554979) (1995686700573) := rfl
  have hInt4 : (1995686700573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1995686700573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3982765406843946958528329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-203336554979 : Int) * (-203336554979 : Int) * (3982765406843946958528329 : Int) = (41345754590727889690441 : Int) * 1995686700573 * 1995686700573 := rfl
  have hBridge8 : (q11EdgeS004G030082P06LogY * q11EdgeS004G030082P06LogY) = N3.frac (41345754590727889690441) (3982765406843946958528329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P06LogY ^ 2) = (q11EdgeS004G030082P06LogY * q11EdgeS004G030082P06LogY) := pow_two q11EdgeS004G030082P06LogY
  have hBridge10 : (q11EdgeS004G030082P06LogY ^ 2) = N3.frac (41345754590727889690441) (3982765406843946958528329) := hBridge9.trans hBridge8
  have hInt11 : (1002129003418179896172213743290562432997944132328069401996037900274367941238535867351521627681219799152773065161939525372649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3982765406843946958528329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3991244728008926366447163054733635863568037349573574387432521553593822437956706343772886817841396822562668786151101510392585776342647287452348273521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (120824390405745578062544294434733626788235193360982913807897904040519516463597505949659374756200328296920321428201 : Int) * (41345754590727889690441 : Int) * (3991244728008926366447163054733635863568037349573574387432521553593822437956706343772886817841396822562668786151101510392585776342647287452348273521 : Int) = (4995575594290254024681804747906949272219971222585578575440696775733810333722353623490188394413617072662584529363744756690605444897526641 : Int) * 1002129003418179896172213743290562432997944132328069401996037900274367941238535867351521627681219799152773065161939525372649 * 3982765406843946958528329 := rfl
  have hBridge15 : (q11EdgeS004G030082P06LogP5 * (q11EdgeS004G030082P06LogY ^ 2)) = N3.frac (4995575594290254024681804747906949272219971222585578575440696775733810333722353623490188394413617072662584529363744756690605444897526641) (3991244728008926366447163054733635863568037349573574387432521553593822437956706343772886817841396822562668786151101510392585776342647287452348273521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3991244728008926366447163054733635863568037349573574387432521553593822437956706343772886817841396822562668786151101510392585776342647287452348273521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3991244728008926366447163054733635863568037349573574387432521553593822437956706343772886817841396822562668786151101510392585776342647287452348273521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4995575594290254024681804747906949272219971222585578575440696775733810333722353623490188394413617072662584529363744756690605444897526641 : Int) * 3991244728008926366447163054733635863568037349573574387432521553593822437956706343772886817841396822562668786151101510392585776342647287452348273521 = (4995575594290254024681804747906949272219971222585578575440696775733810333722353623490188394413617072662584529363744756690605444897526641 : Int) * 3991244728008926366447163054733635863568037349573574387432521553593822437956706343772886817841396822562668786151101510392585776342647287452348273521 := rfl
  have hBridge19 : (q11EdgeS004G030082P06LogP5 * (q11EdgeS004G030082P06LogY ^ 2)) = q11EdgeS004G030082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P06LogY ^ 2) 5 q11EdgeS004G030082P06LogP5 q11EdgeS004G030082P06LogP6 q11EdgeS004G030082P06LogP5_exact hBridge19
def q11EdgeS004G030082P06LogPositive : QI := ⟨((537289092273 : Rat) / 1099511627776), ((134322273069 : Rat) / 274877906944)⟩
theorem q11EdgeS004G030082P06LogPositive_exact : logPos q11EdgeS004G030082P06LogArgument q11EdgeS004G030082P06LogK = q11EdgeS004G030082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G030082P06LogArgument q11EdgeS004G030082P06LogK q11EdgeS004G030082P06LogDown q11EdgeS004G030082P06LogUp q11EdgeS004G030082P06LogY q11EdgeS004G030082P06LogH0 q11EdgeS004G030082P06LogP6 q11EdgeS004G030082P06LogPositive
    q11EdgeS004G030082P06LogDown_exact q11EdgeS004G030082P06LogUp_exact q11EdgeS004G030082P06LogY_exact q11EdgeS004G030082P06LogH0_exact q11EdgeS004G030082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082P06LogDown = N3.frac (896175072797) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G030082P06LogUp = N3.frac (448087536399) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G030082P06LogY = N3.frac (-203336554979) (1995686700573) := rfl
  have hBridge7 : q11EdgeS004G030082P06LogH0 = N3.frac (43018125613322217547341175139892967113124041593746377640717183457356404284125478298841898334245062612256612494234019107012492) (42868851812888806669589143462985170744912054549589635529830510178403517486315145436703980739696624741535292231927413029829985) := rfl
  have hBridge8 : q11EdgeS004G030082P06LogP6 = N3.frac (4995575594290254024681804747906949272219971222585578575440696775733810333722353623490188394413617072662584529363744756690605444897526641) (3991244728008926366447163054733635863568037349573574387432521553593822437956706343772886817841396822562668786151101510392585776342647287452348273521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (896175072797 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 896175072796 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G030082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1995686700573 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1995686700572 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-203336554979 : Int) * 1 < (0 : Int) * 1995686700573 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203336554978 rfl
  have hBridge16 : q11EdgeS004G030082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G030082P06LogY) = N3.frac (203336554979) (1995686700573) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-203336554979) (1995686700573))
  have hInt18 : (1995686700573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (42868851812888806669589143462985170744912054549589635529830510178403517486315145436703980739696624741535292231927413029829985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (85552797431816932138155634295146026757140582771125133341645063575847409412881783276254404534500096995419086264770575997932811991792081405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-203336554979 : Int) * (43018125613322217547341175139892967113124041593746377640717183457356404284125478298841898334245062612256612494234019107012492 : Int) * (85552797431816932138155634295146026757140582771125133341645063575847409412881783276254404534500096995419086264770575997932811991792081405 : Int) = (-8747157463866821183157137394103314323573185595973493099723785883066779801716831455047137052669949692316414045690113946645182063997797668 : Int) * 1995686700573 * 42868851812888806669589143462985170744912054549589635529830510178403517486315145436703980739696624741535292231927413029829985 := rfl
  have hBridge22 : (q11EdgeS004G030082P06LogY * q11EdgeS004G030082P06LogH0) = N3.frac (-8747157463866821183157137394103314323573185595973493099723785883066779801716831455047137052669949692316414045690113946645182063997797668) (85552797431816932138155634295146026757140582771125133341645063575847409412881783276254404534500096995419086264770575997932811991792081405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (85552797431816932138155634295146026757140582771125133341645063575847409412881783276254404534500096995419086264770575997932811991792081405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (85552797431816932138155634295146026757140582771125133341645063575847409412881783276254404534500096995419086264770575997932811991792081405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-8747157463866821183157137394103314323573185595973493099723785883066779801716831455047137052669949692316414045690113946645182063997797668 : Int) * (85552797431816932138155634295146026757140582771125133341645063575847409412881783276254404534500096995419086264770575997932811991792081405 : Int) = (-17494314927733642366314274788206628647146371191946986199447571766133559603433662910094274105339899384632828091380227893290364127995595336 : Int) * 1 * 85552797431816932138155634295146026757140582771125133341645063575847409412881783276254404534500096995419086264770575997932811991792081405 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G030082P06LogY * q11EdgeS004G030082P06LogH0)) = N3.frac (-17494314927733642366314274788206628647146371191946986199447571766133559603433662910094274105339899384632828091380227893290364127995595336) (85552797431816932138155634295146026757140582771125133341645063575847409412881783276254404534500096995419086264770575997932811991792081405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1995686700573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3991244728008926366447163054733635863568037349573574387432521553593822437956706343772886817841396822562668786151101510392585776342647287452348273521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7965274022419515059947044369037513565928120033471718477765388535969363491801034283022370777953262494833698392355306689104976377911147484204065228944017431427533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (203336554979 : Int) * (4995575594290254024681804747906949272219971222585578575440696775733810333722353623490188394413617072662584529363744756690605444897526641 : Int) * (7965274022419515059947044369037513565928120033471718477765388535969363491801034283022370777953262494833698392355306689104976377911147484204065228944017431427533 : Int) = (1015783131480150835973587814103724625866920215883070344537621739093065957992093695284092558327752184361708657071205925608142272139202680858813695539 : Int) * 1995686700573 * 3991244728008926366447163054733635863568037349573574387432521553593822437956706343772886817841396822562668786151101510392585776342647287452348273521 := rfl
  have hBridge32 : ((-q11EdgeS004G030082P06LogY) * q11EdgeS004G030082P06LogP6) = N3.frac (1015783131480150835973587814103724625866920215883070344537621739093065957992093695284092558327752184361708657071205925608142272139202680858813695539) (7965274022419515059947044369037513565928120033471718477765388535969363491801034283022370777953262494833698392355306689104976377911147484204065228944017431427533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1995686700573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1995686700573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3982765406843946958528329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-203336554979 : Int) * (-203336554979 : Int) * (3982765406843946958528329 : Int) = (41345754590727889690441 : Int) * 1995686700573 * 1995686700573 := rfl
  have hBridge37 : (q11EdgeS004G030082P06LogY * q11EdgeS004G030082P06LogY) = N3.frac (41345754590727889690441) (3982765406843946958528329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G030082P06LogY ^ 2) = (q11EdgeS004G030082P06LogY * q11EdgeS004G030082P06LogY) := pow_two q11EdgeS004G030082P06LogY
  have hBridge39 : (q11EdgeS004G030082P06LogY ^ 2) = N3.frac (41345754590727889690441) (3982765406843946958528329) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3982765406843946958528329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3982765406843946958528329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3982765406843946958528329 - (41345754590727889690441 : Int) * 1) * (3982765406843946958528329 : Int) = (3941419652253219068837888 : Int) * 1 * 3982765406843946958528329 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G030082P06LogY ^ 2)) = N3.frac (3941419652253219068837888) (3982765406843946958528329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (7965274022419515059947044369037513565928120033471718477765388535969363491801034283022370777953262494833698392355306689104976377911147484204065228944017431427533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3982765406843946958528329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (7882585179031215259429982387905097781682263573237258704859314550694611966017061114756265905600820038698484455693209762775526476890278950070876939833756432203776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3941419652253219068837888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1015783131480150835973587814103724625866920215883070344537621739093065957992093695284092558327752184361708657071205925608142272139202680858813695539 : Int) * 3982765406843946958528329 * (7882585179031215259429982387905097781682263573237258704859314550694611966017061114756265905600820038698484455693209762775526476890278950070876939833756432203776 : Int) = (1015783131480150835973587814103724625866920215883070344537621739093065957992093695284092558327752184361708657071205925608142272139202680858813695539 : Int) * 7965274022419515059947044369037513565928120033471718477765388535969363491801034283022370777953262494833698392355306689104976377911147484204065228944017431427533 * (3941419652253219068837888 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G030082P06LogY) * q11EdgeS004G030082P06LogP6) / ((1 : Rat) - (q11EdgeS004G030082P06LogY ^ 2))) = N3.frac (1015783131480150835973587814103724625866920215883070344537621739093065957992093695284092558327752184361708657071205925608142272139202680858813695539) (7882585179031215259429982387905097781682263573237258704859314550694611966017061114756265905600820038698484455693209762775526476890278950070876939833756432203776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (7882585179031215259429982387905097781682263573237258704859314550694611966017061114756265905600820038698484455693209762775526476890278950070876939833756432203776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3941292589515607629714991193952548890841131786618629352429657275347305983008530557378132952800410019349242227846604881387763238445139475035438469916878216101888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1015783131480150835973587814103724625866920215883070344537621739093065957992093695284092558327752184361708657071205925608142272139202680858813695539 : Int) * (3941292589515607629714991193952548890841131786618629352429657275347305983008530557378132952800410019349242227846604881387763238445139475035438469916878216101888 : Int) = (1015783131480150835973587814103724625866920215883070344537621739093065957992093695284092558327752184361708657071205925608142272139202680858813695539 : Int) * 1 * 7882585179031215259429982387905097781682263573237258704859314550694611966017061114756265905600820038698484455693209762775526476890278950070876939833756432203776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G030082P06LogY) * q11EdgeS004G030082P06LogP6) / ((1 : Rat) - (q11EdgeS004G030082P06LogY ^ 2)))) = N3.frac (1015783131480150835973587814103724625866920215883070344537621739093065957992093695284092558327752184361708657071205925608142272139202680858813695539) (3941292589515607629714991193952548890841131786618629352429657275347305983008530557378132952800410019349242227846604881387763238445139475035438469916878216101888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G030082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G030082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G030082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G030082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((448087536399 : Int) * 1099511627776 - (896175072797 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G030082P06LogUp - q11EdgeS004G030082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (896175072797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (896175072797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (896175072797 : Int) = (1 : Int) * 1099511627776 * (896175072797 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G030082P06LogUp - q11EdgeS004G030082P06LogDown) / q11EdgeS004G030082P06LogDown) = N3.frac (1) (896175072797) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (85552797431816932138155634295146026757140582771125133341645063575847409412881783276254404534500096995419086264770575997932811991792081405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3941292589515607629714991193952548890841131786618629352429657275347305983008530557378132952800410019349242227846604881387763238445139475035438469916878216101888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1517397646963508937440271609671731322973835737848172300685418051008712803458284264590581186828157857449458257720942879334288846801378697888643810917998113199226880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-17494314927733642366314274788206628647146371191946986199447571766133559603433662910094274105339899384632828091380227893290364127995595336 : Int) * 3941292589515607629714991193952548890841131786618629352429657275347305983008530557378132952800410019349242227846604881387763238445139475035438469916878216101888 - (1015783131480150835973587814103724625866920215883070344537621739093065957992093695284092558327752184361708657071205925608142272139202680858813695539 : Int) * 85552797431816932138155634295146026757140582771125133341645063575847409412881783276254404534500096995419086264770575997932811991792081405) * (1517397646963508937440271609671731322973835737848172300685418051008712803458284264590581186828157857449458257720942879334288846801378697888643810917998113199226880 : Int) = (-310285964965334120416017398317351035511773516465248297117336207417382940564889090140964990863409956452048578378990738337738195225475143806310629755173324320789171 : Int) * 85552797431816932138155634295146026757140582771125133341645063575847409412881783276254404534500096995419086264770575997932811991792081405 * 3941292589515607629714991193952548890841131786618629352429657275347305983008530557378132952800410019349242227846604881387763238445139475035438469916878216101888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G030082P06LogY * q11EdgeS004G030082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G030082P06LogY) * q11EdgeS004G030082P06LogP6) / ((1 : Rat) - (q11EdgeS004G030082P06LogY ^ 2))))) = N3.frac (-310285964965334120416017398317351035511773516465248297117336207417382940564889090140964990863409956452048578378990738337738195225475143806310629755173324320789171) (1517397646963508937440271609671731322973835737848172300685418051008712803458284264590581186828157857449458257720942879334288846801378697888643810917998113199226880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G030082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1517397646963508937440271609671731322973835737848172300685418051008712803458284264590581186828157857449458257720942879334288846801378697888643810917998113199226880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (144710316368437665695216332404301769540198873314683179920713238812323837610081125697191351588073526139207673809141433652333149604928846157898312656211673088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-310285964965334120416017398317351035511773516465248297117336207417382940564889090140964990863409956452048578378990738337738195225475143806310629755173324320789171 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1517397646963508937440271609671731322973835737848172300685418051008712803458284264590581186828157857449458257720942879334288846801378697888643810917998113199226880) * (144710316368437665695216332404301769540198873314683179920713238812323837610081125697191351588073526139207673809141433652333149604928846157898312656211673088000000000000000000000 : Int) = (70714372235843406430541327366228870311676805920420342834625312655985609658640449065562124589509590770362600496831009671448086361901644139015663865903806915622350250412148197821 : Int) * 1517397646963508937440271609671731322973835737848172300685418051008712803458284264590581186828157857449458257720942879334288846801378697888643810917998113199226880 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G030082P06LogY * q11EdgeS004G030082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G030082P06LogY) * q11EdgeS004G030082P06LogP6) / ((1 : Rat) - (q11EdgeS004G030082P06LogY ^ 2))))) + ((q11EdgeS004G030082P06LogK : Rat) * L2.lo)) = N3.frac (70714372235843406430541327366228870311676805920420342834625312655985609658640449065562124589509590770362600496831009671448086361901644139015663865903806915622350250412148197821) (144710316368437665695216332404301769540198873314683179920713238812323837610081125697191351588073526139207673809141433652333149604928846157898312656211673088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (85552797431816932138155634295146026757140582771125133341645063575847409412881783276254404534500096995419086264770575997932811991792081405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3941292589515607629714991193952548890841131786618629352429657275347305983008530557378132952800410019349242227846604881387763238445139475035438469916878216101888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1517397646963508937440271609671731322973835737848172300685418051008712803458284264590581186828157857449458257720942879334288846801378697888643810917998113199226880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-17494314927733642366314274788206628647146371191946986199447571766133559603433662910094274105339899384632828091380227893290364127995595336 : Int) * 3941292589515607629714991193952548890841131786618629352429657275347305983008530557378132952800410019349242227846604881387763238445139475035438469916878216101888 + (1015783131480150835973587814103724625866920215883070344537621739093065957992093695284092558327752184361708657071205925608142272139202680858813695539 : Int) * 85552797431816932138155634295146026757140582771125133341645063575847409412881783276254404534500096995419086264770575997932811991792081405) * (1517397646963508937440271609671731322973835737848172300685418051008712803458284264590581186828157857449458257720942879334288846801378697888643810917998113199226880 : Int) = (-310285964964551967404777682173651372894913648503330768551106243252088971825787429353311078718041205182136209197032222671793366662756874256763443690912037775224141 : Int) * 85552797431816932138155634295146026757140582771125133341645063575847409412881783276254404534500096995419086264770575997932811991792081405 * 3941292589515607629714991193952548890841131786618629352429657275347305983008530557378132952800410019349242227846604881387763238445139475035438469916878216101888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G030082P06LogY * q11EdgeS004G030082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G030082P06LogY) * q11EdgeS004G030082P06LogP6) / ((1 : Rat) - (q11EdgeS004G030082P06LogY ^ 2))))) = N3.frac (-310285964964551967404777682173651372894913648503330768551106243252088971825787429353311078718041205182136209197032222671793366662756874256763443690912037775224141) (1517397646963508937440271609671731322973835737848172300685418051008712803458284264590581186828157857449458257720942879334288846801378697888643810917998113199226880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1517397646963508937440271609671731322973835737848172300685418051008712803458284264590581186828157857449458257720942879334288846801378697888643810917998113199226880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (896175072797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1517397646963508937440271609671731322973835737848172300685418051008712803458284264590581186828157857449458257720942879334288846801378697888643810917998113199226880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-310285964964551967404777682173651372894913648503330768551106243252088971825787429353311078718041205182136209197032222671793366662756874256763443690912037775224141 : Int) * 896175072797 + (1 : Int) * 1517397646963508937440271609671731322973835737848172300685418051008712803458284264590581186828157857449458257720942879334288846801378697888643810917998113199226880) * (1517397646963508937440271609671731322973835737848172300685418051008712803458284264590581186828157857449458257720942879334288846801378697888643810917998113199226880 : Int) = (-310285964962858774084606828479939056362432576494014243680815160240282741970512959490792372346164826759011888847470686397416390387460702265728270575726782055329101 : Int) * 1517397646963508937440271609671731322973835737848172300685418051008712803458284264590581186828157857449458257720942879334288846801378697888643810917998113199226880 * 896175072797 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G030082P06LogY * q11EdgeS004G030082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G030082P06LogY) * q11EdgeS004G030082P06LogP6) / ((1 : Rat) - (q11EdgeS004G030082P06LogY ^ 2))))) + ((q11EdgeS004G030082P06LogUp - q11EdgeS004G030082P06LogDown) / q11EdgeS004G030082P06LogDown)) = N3.frac (-310285964962858774084606828479939056362432576494014243680815160240282741970512959490792372346164826759011888847470686397416390387460702265728270575726782055329101) (1517397646963508937440271609671731322973835737848172300685418051008712803458284264590581186828157857449458257720942879334288846801378697888643810917998113199226880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G030082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1517397646963508937440271609671731322973835737848172300685418051008712803458284264590581186828157857449458257720942879334288846801378697888643810917998113199226880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (144710316368437665695216332404301769540198873314683179920713238812323837610081125697191351588073526139207673809141433652333149604928846157898312656211673088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-310285964962858774084606828479939056362432576494014243680815160240282741970512959490792372346164826759011888847470686397416390387460702265728270575726782055329101 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1517397646963508937440271609671731322973835737848172300685418051008712803458284264590581186828157857449458257720942879334288846801378697888643810917998113199226880) * (144710316368437665695216332404301769540198873314683179920713238812323837610081125697191351588073526139207673809141433652333149604928846157898312656211673088000000000000000000000 : Int) = (70714372236079473852733707077797272419562282183552989849195060858781436655926439656723979459419202849756680727386373307252383150664250227646020466307394348803036610858887214659 : Int) * 1517397646963508937440271609671731322973835737848172300685418051008712803458284264590581186828157857449458257720942879334288846801378697888643810917998113199226880 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G030082P06LogY * q11EdgeS004G030082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G030082P06LogY) * q11EdgeS004G030082P06LogP6) / ((1 : Rat) - (q11EdgeS004G030082P06LogY ^ 2))))) + ((q11EdgeS004G030082P06LogUp - q11EdgeS004G030082P06LogDown) / q11EdgeS004G030082P06LogDown)) + ((q11EdgeS004G030082P06LogK : Rat) * L2.hi)) = N3.frac (70714372236079473852733707077797272419562282183552989849195060858781436655926439656723979459419202849756680727386373307252383150664250227646020466307394348803036610858887214659) (144710316368437665695216332404301769540198873314683179920713238812323837610081125697191351588073526139207673809141433652333149604928846157898312656211673088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (144710316368437665695216332404301769540198873314683179920713238812323837610081125697191351588073526139207673809141433652333149604928846157898312656211673088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (537289092273 : Int) * 144710316368437665695216332404301769540198873314683179920713238812323837610081125697191351588073526139207673809141433652333149604928846157898312656211673088000000000000000000000 ≤ (70714372235843406430541327366228870311676805920420342834625312655985609658640449065562124589509590770362600496831009671448086361901644139015663865903806915622350250412148197821 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53637148115426017410466690336272110442356646061699301228324270163162115457874191522584089367779393673572636911551367035374259169354571066842378832993358893462279871112566276096 rfl
  have hInt115 : (70714372235843406430541327366228870311676805920420342834625312655985609658640449065562124589509590770362600496831009671448086361901644139015663865903806915622350250412148197821 : Int) * 1099511627776 < ((537289092273 : Int)+1) * 144710316368437665695216332404301769540198873314683179920713238812323837610081125697191351588073526139207673809141433652333149604928846157898312656211673088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91073168253011648284749642068029659097842227252983878692388968649161722152206934174607262220294132465635036897590066616958890435574275091055933823218314194537720128887433723903 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G030082P06LogY * q11EdgeS004G030082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G030082P06LogY) * q11EdgeS004G030082P06LogP6) / ((1 : Rat) - (q11EdgeS004G030082P06LogY ^ 2))))) + ((q11EdgeS004G030082P06LogK : Rat) * L2.lo))) = N3.frac (537289092273) 1099511627776 := root129_rdn_cert (537289092273 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (144710316368437665695216332404301769540198873314683179920713238812323837610081125697191351588073526139207673809141433652333149604928846157898312656211673088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((537289092276 : Int)-1) * 144710316368437665695216332404301769540198873314683179920713238812323837610081125697191351588073526139207673809141433652333149604928846157898312656211673088000000000000000000000 < (70714372236079473852733707077797272419562282183552989849195060858781436655926439656723979459419202849756680727386373307252383150664250227646020466307394348803036610858887214659 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23775391018178329309685205136138142827945315429543576129388088504520289326703507221991685594929643471426532984048496918090605309348790828139750727004106017177358825711818768383 rfl
  have hInt119 : (70714372236079473852733707077797272419562282183552989849195060858781436655926439656723979459419202849756680727386373307252383150664250227646020466307394348803036610858887214659 : Int) * 1099511627776 ≤ (537289092276 : Int) * 144710316368437665695216332404301769540198873314683179920713238812323837610081125697191351588073526139207673809141433652333149604928846157898312656211673088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120934925350259336385531127268163626712253557885139603791325150307803548283377618475199665993143882667781140825092936734242544295580055329758561929207567070822641174288181231616 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G030082P06LogY * q11EdgeS004G030082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G030082P06LogY) * q11EdgeS004G030082P06LogP6) / ((1 : Rat) - (q11EdgeS004G030082P06LogY ^ 2))))) + ((q11EdgeS004G030082P06LogUp - q11EdgeS004G030082P06LogDown) / q11EdgeS004G030082P06LogDown)) + ((q11EdgeS004G030082P06LogK : Rat) * L2.hi))) = N3.frac (537289092276) 1099511627776 := root129_rup_cert (537289092276 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G030082P06LogPositive.lo = N3.frac (537289092273) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G030082P06LogPositive.hi = N3.frac (134322273069) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (537289092273 : Int) * 1099511627776 = (537289092273 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G030082P06LogY * q11EdgeS004G030082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G030082P06LogY) * q11EdgeS004G030082P06LogP6) / ((1 : Rat) - (q11EdgeS004G030082P06LogY ^ 2))))) + ((q11EdgeS004G030082P06LogK : Rat) * L2.lo))) = q11EdgeS004G030082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (537289092276 : Int) * 274877906944 = (134322273069 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G030082P06LogY * q11EdgeS004G030082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G030082P06LogY) * q11EdgeS004G030082P06LogP6) / ((1 : Rat) - (q11EdgeS004G030082P06LogY ^ 2))))) + ((q11EdgeS004G030082P06LogUp - q11EdgeS004G030082P06LogDown) / q11EdgeS004G030082P06LogDown)) + ((q11EdgeS004G030082P06LogK : Rat) * L2.hi))) = q11EdgeS004G030082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G030082P06LogValue : QI := ⟨((537289092273 : Rat) / 1099511627776), ((134322273069 : Rat) / 274877906944)⟩
theorem q11EdgeS004G030082P06LogValue_exact : logI q11EdgeS004G030082P06LogArgument = q11EdgeS004G030082P06LogValue := by
  refine q11LogI082_exact q11EdgeS004G030082P06LogArgument q11EdgeS004G030082P06LogK q11EdgeS004G030082P06LogPositive q11EdgeS004G030082P06LogValue q11EdgeS004G030082P06LogK_exact q11EdgeS004G030082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082P06LogArgument = N3.frac (64822738663637467332182911422787082262625201) (39765307621447192390648531926018780025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (39765307621447192390648531926018780025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39765307621447192390648531926018780024999999 rfl
  have hInt7 : (0 : Int) * 39765307621447192390648531926018780025000000 < (64822738663637467332182911422787082262625201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64822738663637467332182911422787082262625200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G030082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G030082P06LogPositive.lo = N3.frac (537289092273) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G030082P06LogPositive.hi = N3.frac (134322273069) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G030082P06LogValue.lo = N3.frac (537289092273) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G030082P06LogValue.hi = N3.frac (134322273069) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (537289092273 : Int) * 1099511627776 = (537289092273 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G030082P06LogPositive.lo = q11EdgeS004G030082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (134322273069 : Int) * 274877906944 = (134322273069 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G030082P06LogPositive.hi = q11EdgeS004G030082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G030082P06AtanMagnitude : Rat := ((5529868747810909598649 : Rat) / 5851776678550000000000)
def q11EdgeS004G030082P06AtanReduced : Rat := ((5529868747810909598649 : Rat) / 5851776678550000000000)
def q11EdgeS004G030082P06AtanRatio : Rat := ((4564144955593638394596 : Rat) / 39996712957632728795947)
def q11EdgeS004G030082P06AtanDown : Rat := ((125468571751 : Rat) / 1099511627776)
def q11EdgeS004G030082P06AtanUp : Rat := ((15683571469 : Rat) / 137438953472)
def q11EdgeS004G030082P06AtanIndex : Nat := 3
theorem q11EdgeS004G030082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G030082P06AtanArgument = q11EdgeS004G030082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS004G030082P06AtanArgument = N3.frac (5529868747810909598649) (5851776678550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5851776678550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5851776678549999999999 rfl
  have hInt5 : (0 : Int) * 5851776678550000000000 ≤ (5529868747810909598649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5529868747810909598649 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G030082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G030082P06AtanMagnitude = N3.frac (5529868747810909598649) (5851776678550000000000) := rfl
  have hInt8 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5529868747810909598649 : Int) * 5851776678550000000000 = (5529868747810909598649 : Int) * 5851776678550000000000 := rfl
  have hBridge11 : q11EdgeS004G030082P06AtanArgument = q11EdgeS004G030082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G030082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS004G030082P06AtanMagnitude = q11EdgeS004G030082P06AtanReduced := by
  have hBridge1 : q11EdgeS004G030082P06AtanMagnitude = N3.frac (5529868747810909598649) (5851776678550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (5851776678550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5851776678549999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (5529868747810909598649 : Int) * 1 ≤ (1 : Int) * 5851776678550000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 321907930739090401351 rfl
  have hBridge6 : q11EdgeS004G030082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G030082P06AtanReduced = N3.frac (5529868747810909598649) (5851776678550000000000) := rfl
  have hInt8 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5529868747810909598649 : Int) * 5851776678550000000000 = (5529868747810909598649 : Int) * 5851776678550000000000 := rfl
  have hBridge11 : q11EdgeS004G030082P06AtanMagnitude = q11EdgeS004G030082P06AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G030082P06AtanIndex_exact : atIdx q11EdgeS004G030082P06AtanReduced = q11EdgeS004G030082P06AtanIndex := by
  have hBridge1 : q11EdgeS004G030082P06AtanReduced = N3.frac (5529868747810909598649) (5851776678550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (5851776678550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5851776678549999999999 rfl
  have hInt12 : (1 : Int) * 5851776678550000000000 ≤ (5529868747810909598649 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38387173303937276789192 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G030082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (5851776678550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5851776678549999999999 rfl
  have hInt24 : (3 : Int) * 5851776678550000000000 ≤ (5529868747810909598649 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26683619946837276789192 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G030082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (5851776678550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5851776678549999999999 rfl
  have hInt36 : (5 : Int) * 5851776678550000000000 ≤ (5529868747810909598649 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14980066589737276789192 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G030082P06AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G030082P06AtanIndex]
theorem q11EdgeS004G030082P06AtanRatio_exact : (q11EdgeS004G030082P06AtanReduced - (q11EdgeS004G030082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS004G030082P06AtanReduced * ((q11EdgeS004G030082P06AtanIndex : Rat) / 4)) = q11EdgeS004G030082P06AtanRatio := by
  have hBridge1 : q11EdgeS004G030082P06AtanReduced = N3.frac (5529868747810909598649) (5851776678550000000000) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G030082P06AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G030082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G030082P06AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G030082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5529868747810909598649 : Int) * 4 - (3 : Int) * 5851776678550000000000) * (5851776678550000000000 : Int) = (1141036238898409598649 : Int) * 5851776678550000000000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G030082P06AtanReduced - ((q11EdgeS004G030082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (1141036238898409598649) (5851776678550000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23407106714200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5529868747810909598649 : Int) * (3 : Int) * (23407106714200000000000 : Int) = (16589606243432728795947 : Int) * 5851776678550000000000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G030082P06AtanReduced * ((q11EdgeS004G030082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (16589606243432728795947) (23407106714200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (23407106714200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23407106714200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 23407106714200000000000 + (16589606243432728795947 : Int) * 1) * (23407106714200000000000 : Int) = (39996712957632728795947 : Int) * 1 * 23407106714200000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G030082P06AtanReduced * ((q11EdgeS004G030082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (39996712957632728795947) (23407106714200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (23407106714200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39996712957632728795947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39996712957632728795947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1141036238898409598649 : Int) * 23407106714200000000000 * (39996712957632728795947 : Int) = (4564144955593638394596 : Int) * 5851776678550000000000 * (39996712957632728795947 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G030082P06AtanReduced - ((q11EdgeS004G030082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G030082P06AtanReduced * ((q11EdgeS004G030082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4564144955593638394596) (39996712957632728795947) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G030082P06AtanRatio = N3.frac (4564144955593638394596) (39996712957632728795947) := rfl
  have hInt35 : (39996712957632728795947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (39996712957632728795947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (4564144955593638394596 : Int) * 39996712957632728795947 = (4564144955593638394596 : Int) * 39996712957632728795947 := rfl
  have hBridge38 : ((q11EdgeS004G030082P06AtanReduced - ((q11EdgeS004G030082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G030082P06AtanReduced * ((q11EdgeS004G030082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G030082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G030082P06AtanDown_exact : rdn q11EdgeS004G030082P06AtanRatio = q11EdgeS004G030082P06AtanDown := by
  have hBridge1 : q11EdgeS004G030082P06AtanRatio = N3.frac (4564144955593638394596) (39996712957632728795947) := rfl
  have hInt2 : 0 < (39996712957632728795947 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (125468571751 : Int) * 39996712957632728795947 ≤ (4564144955593638394596 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1487131592379354405299 rfl
  have hInt4 : (4564144955593638394596 : Int) * 1099511627776 < ((125468571751 : Int)+1) * 39996712957632728795947 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38509581365253374390647 rfl
  have hBridge5 : (rdn q11EdgeS004G030082P06AtanRatio) = N3.frac (125468571751) 1099511627776 := root129_rdn_cert (125468571751 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G030082P06AtanDown = N3.frac (125468571751) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (125468571751 : Int) * 1099511627776 = (125468571751 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G030082P06AtanRatio) = q11EdgeS004G030082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G030082P06AtanUp_exact : rup q11EdgeS004G030082P06AtanRatio = q11EdgeS004G030082P06AtanUp := by
  have hBridge1 : q11EdgeS004G030082P06AtanRatio = N3.frac (4564144955593638394596) (39996712957632728795947) := rfl
  have hInt2 : 0 < (39996712957632728795947 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((125468571752 : Int)-1) * 39996712957632728795947 < (4564144955593638394596 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1487131592379354405298 rfl
  have hInt4 : (4564144955593638394596 : Int) * 1099511627776 ≤ (125468571752 : Int) * 39996712957632728795947 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38509581365253374390648 rfl
  have hBridge5 : (rup q11EdgeS004G030082P06AtanRatio) = N3.frac (125468571752) 1099511627776 := root129_rup_cert (125468571752 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G030082P06AtanUp = N3.frac (15683571469) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (125468571752 : Int) * 137438953472 = (15683571469 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G030082P06AtanRatio) = q11EdgeS004G030082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G030082P06AtanH0 : Rat := ((8908959040956745114427015638618183416898886701787045905396175495014019413925892926443084046942310846709512622020721772777653 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G030082P06AtanH1 : Rat := ((2447967172726440101125862596898140947184388576611265859936627931453042521146455731904514496020248187 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G030082P06AtanH2 : Rat := ((1213150425519955580773511024033666337346705207689172803183680240748883339093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G030082P06AtanH3 : Rat := ((143238861046992644362079745304862294480644289623135 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G030082P06AtanH4 : Rat := ((13156502753285798404913927 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G030082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G030082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G030082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G030082P06AtanP1 : Rat := ((15742362497235835206001 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G030082P06AtanP2 : Rat := ((247821976994377281613900441733383534106412001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G030082P06AtanP3 : Rat := ((3901303396627126844943517996863479220655398095057853580710813618001 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G030082P06AtanP4 : Rat := ((61415732281401662626916731265130210664184276226120843998279706781595656718106581956824001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G030082P06AtanP5 : Rat := ((966828720607013776205707079816656002306949551739249892164918284656202315275662645063564571914352074963536030001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G030082P06AtanP6 : Rat := ((15220168192534356996195112458350028927987293323385941204096644349597300405967388870957850147042701897516888841723476586695671551236001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G030082P06AtanH6_exact : hsum (-q11EdgeS004G030082P06AtanDown ^ 2) 6 0 = q11EdgeS004G030082P06AtanH6 := by
  have hBridge1 : q11EdgeS004G030082P06AtanDown = N3.frac (125468571751) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (125468571751 : Int) * (125468571751 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15742362497235835206001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082P06AtanDown * q11EdgeS004G030082P06AtanDown) = N3.frac (15742362497235835206001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P06AtanDown ^ 2) = (q11EdgeS004G030082P06AtanDown * q11EdgeS004G030082P06AtanDown) := pow_two q11EdgeS004G030082P06AtanDown
  have hBridge8 : (q11EdgeS004G030082P06AtanDown ^ 2) = N3.frac (15742362497235835206001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P06AtanDown ^ 2)) = N3.frac (-15742362497235835206001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15742362497235835206001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G030082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G030082P06AtanH5_exact : hsum (-q11EdgeS004G030082P06AtanDown ^ 2) 5 1 = q11EdgeS004G030082P06AtanH5 := by
  have hBridge1 : q11EdgeS004G030082P06AtanDown = N3.frac (125468571751) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (125468571751 : Int) * (125468571751 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15742362497235835206001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082P06AtanDown * q11EdgeS004G030082P06AtanDown) = N3.frac (15742362497235835206001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P06AtanDown ^ 2) = (q11EdgeS004G030082P06AtanDown * q11EdgeS004G030082P06AtanDown) := pow_two q11EdgeS004G030082P06AtanDown
  have hBridge8 : (q11EdgeS004G030082P06AtanDown ^ 2) = N3.frac (15742362497235835206001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P06AtanDown ^ 2)) = N3.frac (-15742362497235835206001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15742362497235835206001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-15742362497235835206001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G030082P06AtanDown ^ 2)) * q11EdgeS004G030082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G030082P06AtanDown ^ 2)) * q11EdgeS004G030082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G030082P06AtanDown ^ 2)) * q11EdgeS004G030082P06AtanH6)) = q11EdgeS004G030082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082P06AtanDown ^ 2) 5 0 q11EdgeS004G030082P06AtanH6 q11EdgeS004G030082P06AtanH5 q11EdgeS004G030082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0859960148362a0c : q11EdgeS004G030082P06AtanH4 = N3.frac (13156502753285798404913927) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G030082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P06AtanH4_exact : hsum (-q11EdgeS004G030082P06AtanDown ^ 2) 4 2 = q11EdgeS004G030082P06AtanH4 := by
  have hBridge1 : q11EdgeS004G030082P06AtanDown = N3.frac (125468571751) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (125468571751 : Int) * (125468571751 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15742362497235835206001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082P06AtanDown * q11EdgeS004G030082P06AtanDown) = N3.frac (15742362497235835206001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P06AtanDown ^ 2) = (q11EdgeS004G030082P06AtanDown * q11EdgeS004G030082P06AtanDown) := pow_two q11EdgeS004G030082P06AtanDown
  have hBridge8 : (q11EdgeS004G030082P06AtanDown ^ 2) = N3.frac (15742362497235835206001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P06AtanDown ^ 2)) = N3.frac (-15742362497235835206001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15742362497235835206001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P06AtanH4 = N3.frac (13156502753285798404913927) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0859960148362a0c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15742362497235835206001 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-15742362497235835206001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G030082P06AtanDown ^ 2)) * q11EdgeS004G030082P06AtanH5) = N3.frac (-15742362497235835206001) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-15742362497235835206001 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13156502753285798404913927 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G030082P06AtanDown ^ 2)) * q11EdgeS004G030082P06AtanH5)) = N3.frac (13156502753285798404913927) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13156502753285798404913927 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13156502753285798404913927 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G030082P06AtanDown ^ 2)) * q11EdgeS004G030082P06AtanH5)) = q11EdgeS004G030082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082P06AtanDown ^ 2) 4 1 q11EdgeS004G030082P06AtanH5 q11EdgeS004G030082P06AtanH4 q11EdgeS004G030082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_40c2a9acecdc74a7 : q11EdgeS004G030082P06AtanH3 = N3.frac (143238861046992644362079745304862294480644289623135) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G030082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P06AtanH3_exact : hsum (-q11EdgeS004G030082P06AtanDown ^ 2) 3 3 = q11EdgeS004G030082P06AtanH3 := by
  have hBridge1 : q11EdgeS004G030082P06AtanDown = N3.frac (125468571751) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (125468571751 : Int) * (125468571751 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15742362497235835206001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082P06AtanDown * q11EdgeS004G030082P06AtanDown) = N3.frac (15742362497235835206001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P06AtanDown ^ 2) = (q11EdgeS004G030082P06AtanDown * q11EdgeS004G030082P06AtanDown) := pow_two q11EdgeS004G030082P06AtanDown
  have hBridge8 : (q11EdgeS004G030082P06AtanDown ^ 2) = N3.frac (15742362497235835206001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P06AtanDown ^ 2)) = N3.frac (-15742362497235835206001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15742362497235835206001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P06AtanH3 = N3.frac (143238861046992644362079745304862294480644289623135) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_40c2a9acecdc74a7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082P06AtanH4 = N3.frac (13156502753285798404913927) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0859960148362a0c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-15742362497235835206001 : Int) * (13156502753285798404913927 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-207114435538106362869293304864246352184718875927 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082P06AtanDown ^ 2)) * q11EdgeS004G030082P06AtanH4) = N3.frac (-207114435538106362869293304864246352184718875927) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-207114435538106362869293304864246352184718875927 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143238861046992644362079745304862294480644289623135 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G030082P06AtanDown ^ 2)) * q11EdgeS004G030082P06AtanH4)) = N3.frac (143238861046992644362079745304862294480644289623135) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143238861046992644362079745304862294480644289623135 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143238861046992644362079745304862294480644289623135 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G030082P06AtanDown ^ 2)) * q11EdgeS004G030082P06AtanH4)) = q11EdgeS004G030082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082P06AtanDown ^ 2) 3 2 q11EdgeS004G030082P06AtanH4 q11EdgeS004G030082P06AtanH3 q11EdgeS004G030082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_85815d72dd4facb3 : q11EdgeS004G030082P06AtanH2 = N3.frac (1213150425519955580773511024033666337346705207689172803183680240748883339093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G030082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P06AtanH2_exact : hsum (-q11EdgeS004G030082P06AtanDown ^ 2) 2 4 = q11EdgeS004G030082P06AtanH2 := by
  have hBridge1 : q11EdgeS004G030082P06AtanDown = N3.frac (125468571751) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (125468571751 : Int) * (125468571751 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15742362497235835206001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082P06AtanDown * q11EdgeS004G030082P06AtanDown) = N3.frac (15742362497235835206001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P06AtanDown ^ 2) = (q11EdgeS004G030082P06AtanDown * q11EdgeS004G030082P06AtanDown) := pow_two q11EdgeS004G030082P06AtanDown
  have hBridge8 : (q11EdgeS004G030082P06AtanDown ^ 2) = N3.frac (15742362497235835206001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P06AtanDown ^ 2)) = N3.frac (-15742362497235835206001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15742362497235835206001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P06AtanH2 = N3.frac (1213150425519955580773511024033666337346705207689172803183680240748883339093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_85815d72dd4facb3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082P06AtanH3 = N3.frac (143238861046992644362079745304862294480644289623135) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_40c2a9acecdc74a7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-15742362497235835206001 : Int) * (143238861046992644362079745304862294480644289623135 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2254918074292951925542828796235238824348226569126226958918571349380433135 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082P06AtanDown ^ 2)) * q11EdgeS004G030082P06AtanH3) = N3.frac (-2254918074292951925542828796235238824348226569126226958918571349380433135) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2254918074292951925542828796235238824348226569126226958918571349380433135 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1213150425519955580773511024033666337346705207689172803183680240748883339093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G030082P06AtanDown ^ 2)) * q11EdgeS004G030082P06AtanH3)) = N3.frac (1213150425519955580773511024033666337346705207689172803183680240748883339093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1213150425519955580773511024033666337346705207689172803183680240748883339093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1213150425519955580773511024033666337346705207689172803183680240748883339093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G030082P06AtanDown ^ 2)) * q11EdgeS004G030082P06AtanH3)) = q11EdgeS004G030082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082P06AtanDown ^ 2) 2 3 q11EdgeS004G030082P06AtanH3 q11EdgeS004G030082P06AtanH2 q11EdgeS004G030082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f4ad67f434507a3b : q11EdgeS004G030082P06AtanH1 = N3.frac (2447967172726440101125862596898140947184388576611265859936627931453042521146455731904514496020248187) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G030082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P06AtanH1_exact : hsum (-q11EdgeS004G030082P06AtanDown ^ 2) 1 5 = q11EdgeS004G030082P06AtanH1 := by
  have hBridge1 : q11EdgeS004G030082P06AtanDown = N3.frac (125468571751) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (125468571751 : Int) * (125468571751 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15742362497235835206001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082P06AtanDown * q11EdgeS004G030082P06AtanDown) = N3.frac (15742362497235835206001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P06AtanDown ^ 2) = (q11EdgeS004G030082P06AtanDown * q11EdgeS004G030082P06AtanDown) := pow_two q11EdgeS004G030082P06AtanDown
  have hBridge8 : (q11EdgeS004G030082P06AtanDown ^ 2) = N3.frac (15742362497235835206001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P06AtanDown ^ 2)) = N3.frac (-15742362497235835206001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15742362497235835206001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P06AtanH1 = N3.frac (2447967172726440101125862596898140947184388576611265859936627931453042521146455731904514496020248187) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f4ad67f434507a3b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082P06AtanH2 = N3.frac (1213150425519955580773511024033666337346705207689172803183680240748883339093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_85815d72dd4facb3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-15742362497235835206001 : Int) * (1213150425519955580773511024033666337346705207689172803183680240748883339093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-19097853762211044040387473727691745181735146710668089352205125581621262130184103372006714391497093 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082P06AtanDown ^ 2)) * q11EdgeS004G030082P06AtanH2) = N3.frac (-19097853762211044040387473727691745181735146710668089352205125581621262130184103372006714391497093) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-19097853762211044040387473727691745181735146710668089352205125581621262130184103372006714391497093 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2447967172726440101125862596898140947184388576611265859936627931453042521146455731904514496020248187 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G030082P06AtanDown ^ 2)) * q11EdgeS004G030082P06AtanH2)) = N3.frac (2447967172726440101125862596898140947184388576611265859936627931453042521146455731904514496020248187) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2447967172726440101125862596898140947184388576611265859936627931453042521146455731904514496020248187 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2447967172726440101125862596898140947184388576611265859936627931453042521146455731904514496020248187 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G030082P06AtanDown ^ 2)) * q11EdgeS004G030082P06AtanH2)) = q11EdgeS004G030082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082P06AtanDown ^ 2) 1 4 q11EdgeS004G030082P06AtanH2 q11EdgeS004G030082P06AtanH1 q11EdgeS004G030082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b8e1e077df054302 : q11EdgeS004G030082P06AtanH0 = N3.frac (8908959040956745114427015638618183416898886701787045905396175495014019413925892926443084046942310846709512622020721772777653) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G030082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P06AtanH0_exact : hsum (-q11EdgeS004G030082P06AtanDown ^ 2) 0 6 = q11EdgeS004G030082P06AtanH0 := by
  have hBridge1 : q11EdgeS004G030082P06AtanDown = N3.frac (125468571751) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (125468571751 : Int) * (125468571751 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15742362497235835206001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082P06AtanDown * q11EdgeS004G030082P06AtanDown) = N3.frac (15742362497235835206001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P06AtanDown ^ 2) = (q11EdgeS004G030082P06AtanDown * q11EdgeS004G030082P06AtanDown) := pow_two q11EdgeS004G030082P06AtanDown
  have hBridge8 : (q11EdgeS004G030082P06AtanDown ^ 2) = N3.frac (15742362497235835206001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P06AtanDown ^ 2)) = N3.frac (-15742362497235835206001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15742362497235835206001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P06AtanH0 = N3.frac (8908959040956745114427015638618183416898886701787045905396175495014019413925892926443084046942310846709512622020721772777653) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b8e1e077df054302
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082P06AtanH1 = N3.frac (2447967172726440101125862596898140947184388576611265859936627931453042521146455731904514496020248187) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f4ad67f434507a3b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-15742362497235835206001 : Int) * (2447967172726440101125862596898140947184388576611265859936627931453042521146455731904514496020248187 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-38536786614393148730744292372252727653543870366213566562059175399324596362461812948637102173366739215891868864848291770187 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082P06AtanDown ^ 2)) * q11EdgeS004G030082P06AtanH1) = N3.frac (-38536786614393148730744292372252727653543870366213566562059175399324596362461812948637102173366739215891868864848291770187) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-38536786614393148730744292372252727653543870366213566562059175399324596362461812948637102173366739215891868864848291770187 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8908959040956745114427015638618183416898886701787045905396175495014019413925892926443084046942310846709512622020721772777653 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G030082P06AtanDown ^ 2)) * q11EdgeS004G030082P06AtanH1)) = N3.frac (8908959040956745114427015638618183416898886701787045905396175495014019413925892926443084046942310846709512622020721772777653) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8908959040956745114427015638618183416898886701787045905396175495014019413925892926443084046942310846709512622020721772777653 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8908959040956745114427015638618183416898886701787045905396175495014019413925892926443084046942310846709512622020721772777653 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G030082P06AtanDown ^ 2)) * q11EdgeS004G030082P06AtanH1)) = q11EdgeS004G030082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082P06AtanDown ^ 2) 0 5 q11EdgeS004G030082P06AtanH1 q11EdgeS004G030082P06AtanH0 q11EdgeS004G030082P06AtanH1_exact hBridge33
theorem q11EdgeS004G030082P06AtanP0_exact : (q11EdgeS004G030082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G030082P06AtanP0 := by
  have hBridge1 : q11EdgeS004G030082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G030082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_541375c55b811ea0 : q11EdgeS004G030082P06AtanP1 = N3.frac (15742362497235835206001) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G030082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P06AtanP1_exact : (q11EdgeS004G030082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G030082P06AtanP1 := by
  have hBridge1 : q11EdgeS004G030082P06AtanP1 = N3.frac (15742362497235835206001) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_541375c55b811ea0
  have hBridge2 : q11EdgeS004G030082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G030082P06AtanDown = N3.frac (125468571751) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (125468571751 : Int) * (125468571751 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15742362497235835206001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G030082P06AtanDown * q11EdgeS004G030082P06AtanDown) = N3.frac (15742362497235835206001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P06AtanDown ^ 2) = (q11EdgeS004G030082P06AtanDown * q11EdgeS004G030082P06AtanDown) := pow_two q11EdgeS004G030082P06AtanDown
  have hBridge10 : (q11EdgeS004G030082P06AtanDown ^ 2) = N3.frac (15742362497235835206001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15742362497235835206001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15742362497235835206001 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P06AtanP0 * (q11EdgeS004G030082P06AtanDown ^ 2)) = N3.frac (15742362497235835206001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15742362497235835206001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (15742362497235835206001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082P06AtanP0 * (q11EdgeS004G030082P06AtanDown ^ 2)) = q11EdgeS004G030082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P06AtanDown ^ 2) 0 q11EdgeS004G030082P06AtanP0 q11EdgeS004G030082P06AtanP1 q11EdgeS004G030082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b5eaf1b25d3bf97c : q11EdgeS004G030082P06AtanP2 = N3.frac (247821976994377281613900441733383534106412001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G030082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P06AtanP2_exact : (q11EdgeS004G030082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G030082P06AtanP2 := by
  have hBridge1 : q11EdgeS004G030082P06AtanP2 = N3.frac (247821976994377281613900441733383534106412001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b5eaf1b25d3bf97c
  have hBridge2 : q11EdgeS004G030082P06AtanP1 = N3.frac (15742362497235835206001) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_541375c55b811ea0
  have hBridge3 : q11EdgeS004G030082P06AtanDown = N3.frac (125468571751) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (125468571751 : Int) * (125468571751 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15742362497235835206001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G030082P06AtanDown * q11EdgeS004G030082P06AtanDown) = N3.frac (15742362497235835206001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P06AtanDown ^ 2) = (q11EdgeS004G030082P06AtanDown * q11EdgeS004G030082P06AtanDown) := pow_two q11EdgeS004G030082P06AtanDown
  have hBridge10 : (q11EdgeS004G030082P06AtanDown ^ 2) = N3.frac (15742362497235835206001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15742362497235835206001 : Int) * (15742362497235835206001 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (247821976994377281613900441733383534106412001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P06AtanP1 * (q11EdgeS004G030082P06AtanDown ^ 2)) = N3.frac (247821976994377281613900441733383534106412001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (247821976994377281613900441733383534106412001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (247821976994377281613900441733383534106412001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082P06AtanP1 * (q11EdgeS004G030082P06AtanDown ^ 2)) = q11EdgeS004G030082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P06AtanDown ^ 2) 1 q11EdgeS004G030082P06AtanP1 q11EdgeS004G030082P06AtanP2 q11EdgeS004G030082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d0bd44466acdc9aa : q11EdgeS004G030082P06AtanP3 = N3.frac (3901303396627126844943517996863479220655398095057853580710813618001) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G030082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P06AtanP3_exact : (q11EdgeS004G030082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G030082P06AtanP3 := by
  have hBridge1 : q11EdgeS004G030082P06AtanP3 = N3.frac (3901303396627126844943517996863479220655398095057853580710813618001) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d0bd44466acdc9aa
  have hBridge2 : q11EdgeS004G030082P06AtanP2 = N3.frac (247821976994377281613900441733383534106412001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b5eaf1b25d3bf97c
  have hBridge3 : q11EdgeS004G030082P06AtanDown = N3.frac (125468571751) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (125468571751 : Int) * (125468571751 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15742362497235835206001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G030082P06AtanDown * q11EdgeS004G030082P06AtanDown) = N3.frac (15742362497235835206001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P06AtanDown ^ 2) = (q11EdgeS004G030082P06AtanDown * q11EdgeS004G030082P06AtanDown) := pow_two q11EdgeS004G030082P06AtanDown
  have hBridge10 : (q11EdgeS004G030082P06AtanDown ^ 2) = N3.frac (15742362497235835206001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (247821976994377281613900441733383534106412001 : Int) * (15742362497235835206001 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3901303396627126844943517996863479220655398095057853580710813618001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P06AtanP2 * (q11EdgeS004G030082P06AtanDown ^ 2)) = N3.frac (3901303396627126844943517996863479220655398095057853580710813618001) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3901303396627126844943517996863479220655398095057853580710813618001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3901303396627126844943517996863479220655398095057853580710813618001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082P06AtanP2 * (q11EdgeS004G030082P06AtanDown ^ 2)) = q11EdgeS004G030082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P06AtanDown ^ 2) 2 q11EdgeS004G030082P06AtanP2 q11EdgeS004G030082P06AtanP3 q11EdgeS004G030082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2f21de79a36eb4b7 : q11EdgeS004G030082P06AtanP4 = N3.frac (61415732281401662626916731265130210664184276226120843998279706781595656718106581956824001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G030082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P06AtanP4_exact : (q11EdgeS004G030082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G030082P06AtanP4 := by
  have hBridge1 : q11EdgeS004G030082P06AtanP4 = N3.frac (61415732281401662626916731265130210664184276226120843998279706781595656718106581956824001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2f21de79a36eb4b7
  have hBridge2 : q11EdgeS004G030082P06AtanP3 = N3.frac (3901303396627126844943517996863479220655398095057853580710813618001) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d0bd44466acdc9aa
  have hBridge3 : q11EdgeS004G030082P06AtanDown = N3.frac (125468571751) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (125468571751 : Int) * (125468571751 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15742362497235835206001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G030082P06AtanDown * q11EdgeS004G030082P06AtanDown) = N3.frac (15742362497235835206001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P06AtanDown ^ 2) = (q11EdgeS004G030082P06AtanDown * q11EdgeS004G030082P06AtanDown) := pow_two q11EdgeS004G030082P06AtanDown
  have hBridge10 : (q11EdgeS004G030082P06AtanDown ^ 2) = N3.frac (15742362497235835206001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3901303396627126844943517996863479220655398095057853580710813618001 : Int) * (15742362497235835206001 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (61415732281401662626916731265130210664184276226120843998279706781595656718106581956824001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P06AtanP3 * (q11EdgeS004G030082P06AtanDown ^ 2)) = N3.frac (61415732281401662626916731265130210664184276226120843998279706781595656718106581956824001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (61415732281401662626916731265130210664184276226120843998279706781595656718106581956824001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (61415732281401662626916731265130210664184276226120843998279706781595656718106581956824001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082P06AtanP3 * (q11EdgeS004G030082P06AtanDown ^ 2)) = q11EdgeS004G030082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P06AtanDown ^ 2) 3 q11EdgeS004G030082P06AtanP3 q11EdgeS004G030082P06AtanP4 q11EdgeS004G030082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5f3e32be5828d990 : q11EdgeS004G030082P06AtanP5 = N3.frac (966828720607013776205707079816656002306949551739249892164918284656202315275662645063564571914352074963536030001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G030082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P06AtanP5_exact : (q11EdgeS004G030082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G030082P06AtanP5 := by
  have hBridge1 : q11EdgeS004G030082P06AtanP5 = N3.frac (966828720607013776205707079816656002306949551739249892164918284656202315275662645063564571914352074963536030001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5f3e32be5828d990
  have hBridge2 : q11EdgeS004G030082P06AtanP4 = N3.frac (61415732281401662626916731265130210664184276226120843998279706781595656718106581956824001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2f21de79a36eb4b7
  have hBridge3 : q11EdgeS004G030082P06AtanDown = N3.frac (125468571751) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (125468571751 : Int) * (125468571751 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15742362497235835206001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G030082P06AtanDown * q11EdgeS004G030082P06AtanDown) = N3.frac (15742362497235835206001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P06AtanDown ^ 2) = (q11EdgeS004G030082P06AtanDown * q11EdgeS004G030082P06AtanDown) := pow_two q11EdgeS004G030082P06AtanDown
  have hBridge10 : (q11EdgeS004G030082P06AtanDown ^ 2) = N3.frac (15742362497235835206001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (61415732281401662626916731265130210664184276226120843998279706781595656718106581956824001 : Int) * (15742362497235835206001 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (966828720607013776205707079816656002306949551739249892164918284656202315275662645063564571914352074963536030001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P06AtanP4 * (q11EdgeS004G030082P06AtanDown ^ 2)) = N3.frac (966828720607013776205707079816656002306949551739249892164918284656202315275662645063564571914352074963536030001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (966828720607013776205707079816656002306949551739249892164918284656202315275662645063564571914352074963536030001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (966828720607013776205707079816656002306949551739249892164918284656202315275662645063564571914352074963536030001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082P06AtanP4 * (q11EdgeS004G030082P06AtanDown ^ 2)) = q11EdgeS004G030082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P06AtanDown ^ 2) 4 q11EdgeS004G030082P06AtanP4 q11EdgeS004G030082P06AtanP5 q11EdgeS004G030082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1e078c421eb778f9 : q11EdgeS004G030082P06AtanP6 = N3.frac (15220168192534356996195112458350028927987293323385941204096644349597300405967388870957850147042701897516888841723476586695671551236001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G030082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P06AtanP6_exact : (q11EdgeS004G030082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G030082P06AtanP6 := by
  have hBridge1 : q11EdgeS004G030082P06AtanP6 = N3.frac (15220168192534356996195112458350028927987293323385941204096644349597300405967388870957850147042701897516888841723476586695671551236001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1e078c421eb778f9
  have hBridge2 : q11EdgeS004G030082P06AtanP5 = N3.frac (966828720607013776205707079816656002306949551739249892164918284656202315275662645063564571914352074963536030001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5f3e32be5828d990
  have hBridge3 : q11EdgeS004G030082P06AtanDown = N3.frac (125468571751) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (125468571751 : Int) * (125468571751 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15742362497235835206001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G030082P06AtanDown * q11EdgeS004G030082P06AtanDown) = N3.frac (15742362497235835206001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P06AtanDown ^ 2) = (q11EdgeS004G030082P06AtanDown * q11EdgeS004G030082P06AtanDown) := pow_two q11EdgeS004G030082P06AtanDown
  have hBridge10 : (q11EdgeS004G030082P06AtanDown ^ 2) = N3.frac (15742362497235835206001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (966828720607013776205707079816656002306949551739249892164918284656202315275662645063564571914352074963536030001 : Int) * (15742362497235835206001 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (15220168192534356996195112458350028927987293323385941204096644349597300405967388870957850147042701897516888841723476586695671551236001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P06AtanP5 * (q11EdgeS004G030082P06AtanDown ^ 2)) = N3.frac (15220168192534356996195112458350028927987293323385941204096644349597300405967388870957850147042701897516888841723476586695671551236001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15220168192534356996195112458350028927987293323385941204096644349597300405967388870957850147042701897516888841723476586695671551236001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (15220168192534356996195112458350028927987293323385941204096644349597300405967388870957850147042701897516888841723476586695671551236001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082P06AtanP5 * (q11EdgeS004G030082P06AtanDown ^ 2)) = q11EdgeS004G030082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P06AtanDown ^ 2) 5 q11EdgeS004G030082P06AtanP5 q11EdgeS004G030082P06AtanP6 q11EdgeS004G030082P06AtanP5_exact hBridge19
def q11EdgeS004G030082P06AtanSeries : QI := ⟨((17567296121321984574168291003456128665544944075536340521839644684067065540599512756275978514655878805682994095094000470487870632497006392021467755984953922238849 : Rat) / (45045 * 2 ^ 520)), ((17567296121475837631278220958245149317000205963681901133493813727774416175241877965115733060874912718831296657619277120801692861826341477541471065589501220931199 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G030082P06AtanShifted : QI := ⟨((11163764034772524443068860828888781572057005019094698325648774552377891053269199781738045422174069170925903661910317672106880709073570040343943453222883072980303259862695794609 : Rat) / (4295825958251953125 * 2 ^ 520)), ((11163764034787197013990238235971273666932430524627236862711430945453340828080510741754225550516421811228774690050583543205236802051346540392117776264729435743004170292858857551 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G030082P06AtanPositive : QI := ⟨((11163764034772524443068860828888781572057005019094698325648774552377891053269199781738045422174069170925903661910317672106880709073570040343943453222883072980303259862695794609 : Rat) / (4295825958251953125 * 2 ^ 520)), ((11163764034787197013990238235971273666932430524627236862711430945453340828080510741754225550516421811228774690050583543205236802051346540392117776264729435743004170292858857551 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G030082P06AtanValue : QI := ⟨((832465131309 : Rat) / 1099511627776), ((52029070707 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_f71e1397d0bb2513 : q11EdgeS004G030082P06AtanSeries.lo = N3.frac (17567296121321984574168291003456128665544944075536340521839644684067065540599512756275978514655878805682994095094000470487870632497006392021467755984953922238849) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G030082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f2ef002ef766f3ee : q11EdgeS004G030082P06AtanSeries.hi = N3.frac (17567296121475837631278220958245149317000205963681901133493813727774416175241877965115733060874912718831296657619277120801692861826341477541471065589501220931199) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G030082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P06AtanSeries_exact : atser q11EdgeS004G030082P06AtanRatio = q11EdgeS004G030082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G030082P06AtanRatio q11EdgeS004G030082P06AtanDown q11EdgeS004G030082P06AtanUp q11EdgeS004G030082P06AtanH0 q11EdgeS004G030082P06AtanP6 q11EdgeS004G030082P06AtanSeries
    q11EdgeS004G030082P06AtanDown_exact q11EdgeS004G030082P06AtanUp_exact q11EdgeS004G030082P06AtanH0_exact q11EdgeS004G030082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082P06AtanDown = N3.frac (125468571751) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G030082P06AtanUp = N3.frac (15683571469) (137438953472) := rfl
  have hBridge6 : q11EdgeS004G030082P06AtanH0 = N3.frac (8908959040956745114427015638618183416898886701787045905396175495014019413925892926443084046942310846709512622020721772777653) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b8e1e077df054302
  have hBridge7 : q11EdgeS004G030082P06AtanP6 = N3.frac (15220168192534356996195112458350028927987293323385941204096644349597300405967388870957850147042701897516888841723476586695671551236001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1e078c421eb778f9
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (125468571751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 125468571751 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G030082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (125468571751 : Int) * (8908959040956745114427015638618183416898886701787045905396175495014019413925892926443084046942310846709512622020721772777653 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1117794366657001522076904716906764632536456312055187709103530803177154437587067865238167455961504780628118046670247072356560873999880403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G030082P06AtanDown * q11EdgeS004G030082P06AtanH0) = N3.frac (1117794366657001522076904716906764632536456312055187709103530803177154437587067865238167455961504780628118046670247072356560873999880403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (125468571751 : Int) * (15220168192534356996195112458350028927987293323385941204096644349597300405967388870957850147042701897516888841723476586695671551236001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1909652764927284953309755301476004603624099324361532210230867156715777613942020759121893901270933143489501616372073304618994438027383664202807751 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G030082P06AtanDown * q11EdgeS004G030082P06AtanP6) = N3.frac (1909652764927284953309755301476004603624099324361532210230867156715777613942020759121893901270933143489501616372073304618994438027383664202807751) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1909652764927284953309755301476004603624099324361532210230867156715777613942020759121893901270933143489501616372073304618994438027383664202807751 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1909652764927284953309755301476004603624099324361532210230867156715777613942020759121893901270933143489501616372073304618994438027383664202807751 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G030082P06AtanDown * q11EdgeS004G030082P06AtanP6) / (13 : Rat)) = N3.frac (1909652764927284953309755301476004603624099324361532210230867156715777613942020759121893901270933143489501616372073304618994438027383664202807751) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1117794366657001522076904716906764632536456312055187709103530803177154437587067865238167455961504780628118046670247072356560873999880403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1909652764927284953309755301476004603624099324361532210230867156715777613942020759121893901270933143489501616372073304618994438027383664202807751 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17567296121321984574168291003456128665544944075536340521839644684067065540599512756275978514655878805682994095094000470487870632497006392021467755984953922238849 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G030082P06AtanDown * q11EdgeS004G030082P06AtanH0) - ((q11EdgeS004G030082P06AtanDown * q11EdgeS004G030082P06AtanP6) / (13 : Rat))) = N3.frac (17567296121321984574168291003456128665544944075536340521839644684067065540599512756275978514655878805682994095094000470487870632497006392021467755984953922238849) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1117794366657001522076904716906764632536456312055187709103530803177154437587067865238167455961504780628118046670247072356560873999880403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1909652764927284953309755301476004603624099324361532210230867156715777613942020759121893901270933143489501616372073304618994438027383664202807751 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17567296121335218467829237088182565269784172787439455530157470102283965449995553095140596718516593530418801661778382716689329100498016023476997524777879379953279 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G030082P06AtanDown * q11EdgeS004G030082P06AtanH0) + ((q11EdgeS004G030082P06AtanDown * q11EdgeS004G030082P06AtanP6) / (13 : Rat))) = N3.frac (17567296121335218467829237088182565269784172787439455530157470102283965449995553095140596718516593530418801661778382716689329100498016023476997524777879379953279) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((15683571469 : Int) * 1099511627776 - (125468571751 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G030082P06AtanUp - q11EdgeS004G030082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((17567296121335218467829237088182565269784172787439455530157470102283965449995553095140596718516593530418801661778382716689329100498016023476997524777879379953279 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17567296121475837631278220958245149317000205963681901133493813727774416175241877965115733060874912718831296657619277120801692861826341477541471065589501220931199 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G030082P06AtanDown * q11EdgeS004G030082P06AtanH0) + ((q11EdgeS004G030082P06AtanDown * q11EdgeS004G030082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G030082P06AtanUp - q11EdgeS004G030082P06AtanDown)) = N3.frac (17567296121475837631278220958245149317000205963681901133493813727774416175241877965115733060874912718831296657619277120801692861826341477541471065589501220931199) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G030082P06AtanSeries.lo = N3.frac (17567296121321984574168291003456128665544944075536340521839644684067065540599512756275978514655878805682994095094000470487870632497006392021467755984953922238849) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f71e1397d0bb2513
  have hBridge52 : q11EdgeS004G030082P06AtanSeries.hi = N3.frac (17567296121475837631278220958245149317000205963681901133493813727774416175241877965115733060874912718831296657619277120801692861826341477541471065589501220931199) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2ef002ef766f3ee
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (17567296121321984574168291003456128665544944075536340521839644684067065540599512756275978514655878805682994095094000470487870632497006392021467755984953922238849 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17567296121321984574168291003456128665544944075536340521839644684067065540599512756275978514655878805682994095094000470487870632497006392021467755984953922238849 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G030082P06AtanDown * q11EdgeS004G030082P06AtanH0) - ((q11EdgeS004G030082P06AtanDown * q11EdgeS004G030082P06AtanP6) / (13 : Rat))) = q11EdgeS004G030082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (17567296121475837631278220958245149317000205963681901133493813727774416175241877965115733060874912718831296657619277120801692861826341477541471065589501220931199 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17567296121475837631278220958245149317000205963681901133493813727774416175241877965115733060874912718831296657619277120801692861826341477541471065589501220931199 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G030082P06AtanDown * q11EdgeS004G030082P06AtanH0) + ((q11EdgeS004G030082P06AtanDown * q11EdgeS004G030082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G030082P06AtanUp - q11EdgeS004G030082P06AtanDown)) = q11EdgeS004G030082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_13d3920a8cb0a7da : q11EdgeS004G030082P06AtanShifted.lo = N3.frac (11163764034772524443068860828888781572057005019094698325648774552377891053269199781738045422174069170925903661910317672106880709073570040343943453222883072980303259862695794609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G030082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7b2293983a361926 : q11EdgeS004G030082P06AtanShifted.hi = N3.frac (11163764034787197013990238235971273666932430524627236862711430945453340828080510741754225550516421811228774690050583543205236802051346540392117776264729435743004170292858857551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G030082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P06AtanShifted_exact : atanS q11EdgeS004G030082P06AtanReduced = q11EdgeS004G030082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G030082P06AtanReduced q11EdgeS004G030082P06AtanRatio q11EdgeS004G030082P06AtanIndex q11EdgeS004G030082P06AtanSeries q11EdgeS004G030082P06AtanShifted
    q11EdgeS004G030082P06AtanIndex_exact q11EdgeS004G030082P06AtanRatio_exact q11EdgeS004G030082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G030082P06AtanSeries.lo = N3.frac (17567296121321984574168291003456128665544944075536340521839644684067065540599512756275978514655878805682994095094000470487870632497006392021467755984953922238849) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f71e1397d0bb2513
  have hBridge9 : q11EdgeS004G030082P06AtanSeries.hi = N3.frac (17567296121475837631278220958245149317000205963681901133493813727774416175241877965115733060874912718831296657619277120801692861826341477541471065589501220931199) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2ef002ef766f3ee
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (17567296121321984574168291003456128665544944075536340521839644684067065540599512756275978514655878805682994095094000470487870632497006392021467755984953922238849 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (11163764034772524443068860828888781572057005019094698325648774552377891053269199781738045422174069170925903661910317672106880709073570040343943453222883072980303259862695794609 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G030082P06AtanSeries.lo) = N3.frac (11163764034772524443068860828888781572057005019094698325648774552377891053269199781738045422174069170925903661910317672106880709073570040343943453222883072980303259862695794609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (17567296121475837631278220958245149317000205963681901133493813727774416175241877965115733060874912718831296657619277120801692861826341477541471065589501220931199 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (11163764034787197013990238235971273666932430524627236862711430945453340828080510741754225550516421811228774690050583543205236802051346540392117776264729435743004170292858857551 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G030082P06AtanSeries.hi) = N3.frac (11163764034787197013990238235971273666932430524627236862711430945453340828080510741754225550516421811228774690050583543205236802051346540392117776264729435743004170292858857551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G030082P06AtanShifted.lo = N3.frac (11163764034772524443068860828888781572057005019094698325648774552377891053269199781738045422174069170925903661910317672106880709073570040343943453222883072980303259862695794609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_13d3920a8cb0a7da
  have hBridge21 : q11EdgeS004G030082P06AtanShifted.hi = N3.frac (11163764034787197013990238235971273666932430524627236862711430945453340828080510741754225550516421811228774690050583543205236802051346540392117776264729435743004170292858857551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7b2293983a361926
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (11163764034772524443068860828888781572057005019094698325648774552377891053269199781738045422174069170925903661910317672106880709073570040343943453222883072980303259862695794609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11163764034772524443068860828888781572057005019094698325648774552377891053269199781738045422174069170925903661910317672106880709073570040343943453222883072980303259862695794609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G030082P06AtanSeries.lo) = q11EdgeS004G030082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (11163764034787197013990238235971273666932430524627236862711430945453340828080510741754225550516421811228774690050583543205236802051346540392117776264729435743004170292858857551 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11163764034787197013990238235971273666932430524627236862711430945453340828080510741754225550516421811228774690050583543205236802051346540392117776264729435743004170292858857551 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G030082P06AtanSeries.hi) = q11EdgeS004G030082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G030082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_fdf388e96b5ad957 : q11EdgeS004G030082P06AtanPositive.lo = N3.frac (11163764034772524443068860828888781572057005019094698325648774552377891053269199781738045422174069170925903661910317672106880709073570040343943453222883072980303259862695794609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G030082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8151e2cbc99f790d : q11EdgeS004G030082P06AtanPositive.hi = N3.frac (11163764034787197013990238235971273666932430524627236862711430945453340828080510741754225550516421811228774690050583543205236802051346540392117776264729435743004170292858857551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G030082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P06AtanPositive_exact : atanP q11EdgeS004G030082P06AtanMagnitude = q11EdgeS004G030082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G030082P06AtanMagnitude q11EdgeS004G030082P06AtanReduced q11EdgeS004G030082P06AtanShifted q11EdgeS004G030082P06AtanPositive
    q11EdgeS004G030082P06AtanReduced_exact q11EdgeS004G030082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082P06AtanMagnitude = N3.frac (5529868747810909598649) (5851776678550000000000) := rfl
  have hInt5 : 0 < (5851776678550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5851776678549999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (5529868747810909598649 : Int) * 1 ≤ (1 : Int) * 5851776678550000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 321907930739090401351 rfl
  have hBridge8 : q11EdgeS004G030082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G030082P06AtanShifted.lo = N3.frac (11163764034772524443068860828888781572057005019094698325648774552377891053269199781738045422174069170925903661910317672106880709073570040343943453222883072980303259862695794609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_13d3920a8cb0a7da
  have hBridge10 : q11EdgeS004G030082P06AtanShifted.hi = N3.frac (11163764034787197013990238235971273666932430524627236862711430945453340828080510741754225550516421811228774690050583543205236802051346540392117776264729435743004170292858857551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7b2293983a361926
  have hBridge11 : q11EdgeS004G030082P06AtanPositive.lo = N3.frac (11163764034772524443068860828888781572057005019094698325648774552377891053269199781738045422174069170925903661910317672106880709073570040343943453222883072980303259862695794609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fdf388e96b5ad957
  have hBridge12 : q11EdgeS004G030082P06AtanPositive.hi = N3.frac (11163764034787197013990238235971273666932430524627236862711430945453340828080510741754225550516421811228774690050583543205236802051346540392117776264729435743004170292858857551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8151e2cbc99f790d
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (11163764034772524443068860828888781572057005019094698325648774552377891053269199781738045422174069170925903661910317672106880709073570040343943453222883072980303259862695794609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11163764034772524443068860828888781572057005019094698325648774552377891053269199781738045422174069170925903661910317672106880709073570040343943453222883072980303259862695794609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G030082P06AtanShifted.lo = q11EdgeS004G030082P06AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (11163764034787197013990238235971273666932430524627236862711430945453340828080510741754225550516421811228774690050583543205236802051346540392117776264729435743004170292858857551 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11163764034787197013990238235971273666932430524627236862711430945453340828080510741754225550516421811228774690050583543205236802051346540392117776264729435743004170292858857551 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G030082P06AtanShifted.hi = q11EdgeS004G030082P06AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G030082P06AtanValue_exact : atanI q11EdgeS004G030082P06AtanArgument = q11EdgeS004G030082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G030082P06AtanArgument q11EdgeS004G030082P06AtanMagnitude q11EdgeS004G030082P06AtanPositive q11EdgeS004G030082P06AtanValue
    q11EdgeS004G030082P06AtanMagnitude_exact q11EdgeS004G030082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082P06AtanArgument = N3.frac (5529868747810909598649) (5851776678550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5851776678550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5851776678549999999999 rfl
  have hInt7 : (0 : Int) * 5851776678550000000000 ≤ (5529868747810909598649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5529868747810909598649 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G030082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G030082P06AtanPositive.lo = N3.frac (11163764034772524443068860828888781572057005019094698325648774552377891053269199781738045422174069170925903661910317672106880709073570040343943453222883072980303259862695794609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fdf388e96b5ad957
  have hBridge10 : q11EdgeS004G030082P06AtanPositive.hi = N3.frac (11163764034787197013990238235971273666932430524627236862711430945453340828080510741754225550516421811228774690050583543205236802051346540392117776264729435743004170292858857551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8151e2cbc99f790d
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (832465131309 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (11163764034772524443068860828888781572057005019094698325648774552377891053269199781738045422174069170925903661910317672106880709073570040343943453222883072980303259862695794609 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14287392198540940970307491593678230477172819026427168168700085503663013558890293433363027012609333317916370551581975260038575689193196998349411229280733509751779390051355459584 rfl
  have hInt13 : (11163764034772524443068860828888781572057005019094698325648774552377891053269199781738045422174069170925903661910317672106880709073570040343943453222883072980303259862695794609 : Int) * 1099511627776 < ((832465131309 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 457595794727230083166921395681689903987045069973817175527400463926021127014563099108663118272701957969798517070619079822443442917743754659307123245610682248220609948644540415 rfl
  have hBridge14 : (rdn q11EdgeS004G030082P06AtanPositive.lo) = N3.frac (832465131309) 1099511627776 := root129_rdn_cert (832465131309 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((832465131312 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (11163764034787197013990238235971273666932430524627236862711430945453340828080510741754225550516421811228774690050583543205236802051346540392117776264729435743004170292858857551 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 930078549427075840659739962089715243562231452836233933205790254602101090980044579744390891666408562838462395048887367999179986059607837079332609950315571057545094519718936575 rfl
  have hInt17 : (11163764034787197013990238235971273666932430524627236862711430945453340828080510741754225550516421811228774690050583543205236802051346540392117776264729435743004170292858857551 : Int) * 1099511627776 ≤ (832465131312 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13814909443841095212814673027270205137597632643564751411021695712986933594924811952727299239215626713047706673603706971861839146051332915929385742576028620942454905480281063424 rfl
  have hBridge18 : (rup q11EdgeS004G030082P06AtanPositive.hi) = N3.frac (832465131312) 1099511627776 := root129_rup_cert (832465131312 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G030082P06AtanValue.lo = N3.frac (832465131309) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G030082P06AtanValue.hi = N3.frac (52029070707) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (832465131309 : Int) * 1099511627776 = (832465131309 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G030082P06AtanPositive.lo) = q11EdgeS004G030082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (832465131312 : Int) * 68719476736 = (52029070707 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G030082P06AtanPositive.hi) = q11EdgeS004G030082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G030082P06 : EV := ⟨⟨((43897125865 : Rat) / 1099511627776), ((21948562935 : Rat) / 549755813888)⟩, ⟨((537289092273 : Rat) / 2199023255552), ((134322273069 : Rat) / 549755813888)⟩, ⟨((832465131309 : Rat) / 1099511627776), ((52029070707 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS004G030082P06AtU_exact : edge q11EdgeS004G030082P06U q11EdgeS004G030082Y = q11EdgeS004G030082P06 := by
  refine q11Edge082_exact q11EdgeS004G030082P06U q11EdgeS004G030082Y q11EdgeS004G030082P06LogArgument q11EdgeS004G030082P06AtanArgument q11EdgeS004G030082P06LogValue q11EdgeS004G030082P06AtanValue q11EdgeS004G030082P06
    q11EdgeS004G030082P06LogArgument_exact q11EdgeS004G030082P06AtanArgument_exact q11EdgeS004G030082P06LogValue_exact q11EdgeS004G030082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082P06U = N3.frac (5529868747810909598649) (6305973962953478005000) := rfl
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
  have hInt18 : (0 : Int) * 6305973962953478005000 ≤ (5529868747810909598649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5529868747810909598649 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G030082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1261194792590695601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1261194792590695600 rfl
  have hInt22 : (0 : Int) * 1261194792590695601 ≤ (1170355335710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1170355335710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G030082P06LogValue.lo = N3.frac (537289092273) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G030082P06LogValue.hi = N3.frac (134322273069) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (537289092273 : Int) * (2199023255552 : Int) = (537289092273 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P06LogValue.lo) = N3.frac (537289092273) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (134322273069 : Int) * (549755813888 : Int) = (134322273069 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P06LogValue.hi) = N3.frac (134322273069) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G030082P06AtanValue.lo = N3.frac (832465131309) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G030082P06AtanValue.hi = N3.frac (52029070707) (68719476736) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((537289092273 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1661734163279 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1661734163279) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (13866983393440104243676326133760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5529868747810909598649 : Int) * (-1661734163279 : Int) * (13866983393440104243676326133760000 : Int) = (-9189171816686253324818905723810071 : Int) * 6305973962953478005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G030082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P06LogValue.lo) - (1 : Rat))) = N3.frac (-9189171816686253324818905723810071) (13866983393440104243676326133760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (10833580776125081440372129792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1170355335710000000 : Int) * (832465131309 : Int) * (10833580776125081440372129792 : Int) = (7611562564218858802690546875 : Int) * 1261194792590695601 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G030082Y * q11EdgeS004G030082P06AtanValue.lo) = N3.frac (7611562564218858802690546875) (10833580776125081440372129792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (13866983393440104243676326133760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (10833580776125081440372129792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (13866983393440104243676326133760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-9189171816686253324818905723810071 : Int) * 10833580776125081440372129792 + (7611562564218858802690546875 : Int) * 13866983393440104243676326133760000) * (13866983393440104243676326133760000 : Int) = (553628265513885942624994276189929 : Int) * 13866983393440104243676326133760000 * 10833580776125081440372129792 := rfl
  have hBridge57 : ((q11EdgeS004G030082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082P06AtanValue.lo)) = N3.frac (553628265513885942624994276189929) (13866983393440104243676326133760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((134322273069 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-415433540819 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P06LogValue.hi) - (1 : Rat)) = N3.frac (-415433540819) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3466745848360026060919081533440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5529868747810909598649 : Int) * (-415433540819 : Int) * (3466745848360026060919081533440000 : Int) = (-2297292954167415929643868248753531 : Int) * 6305973962953478005000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G030082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P06LogValue.hi) - (1 : Rat))) = N3.frac (-2297292954167415929643868248753531) (3466745848360026060919081533440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (677098798507817590023258112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1170355335710000000 : Int) * (52029070707 : Int) * (677098798507817590023258112 : Int) = (475722660265393062866953125 : Int) * 1261194792590695601 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS004G030082Y * q11EdgeS004G030082P06AtanValue.hi) = N3.frac (475722660265393062866953125) (677098798507817590023258112) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3466745848360026060919081533440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (677098798507817590023258112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3466745848360026060919081533440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2297292954167415929643868248753531 : Int) * 677098798507817590023258112 + (475722660265393062866953125 : Int) * 3466745848360026060919081533440000) * (3466745848360026060919081533440000 : Int) = (138407066391396552234931751246469 : Int) * 3466745848360026060919081533440000 * 677098798507817590023258112 := rfl
  have hBridge77 : ((q11EdgeS004G030082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082P06AtanValue.hi)) = N3.frac (138407066391396552234931751246469) (3466745848360026060919081533440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (13866983393440104243676326133760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (43897125865 : Int) * 13866983393440104243676326133760000 ≤ (553628265513885942624994276189929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8271186583431280341820208425467904 rfl
  have hInt80 : (553628265513885942624994276189929 : Int) * 1099511627776 < ((43897125865 : Int)+1) * 13866983393440104243676326133760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5595796810008823901856117708292095 rfl
  have hBridge81 : (rdn ((q11EdgeS004G030082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082P06AtanValue.lo))) = N3.frac (43897125865) 1099511627776 := root129_rdn_cert (43897125865 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3466745848360026060919081533440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((43897125870 : Int)-1) * 3466745848360026060919081533440000 < (138407066391396552234931751246469 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2412074245458836683982234602962943 rfl
  have hInt84 : (138407066391396552234931751246469 : Int) * 1099511627776 ≤ (43897125870 : Int) * 3466745848360026060919081533440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1054671602901189376936846930477056 rfl
  have hBridge85 : (rup ((q11EdgeS004G030082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082P06AtanValue.hi))) = N3.frac (43897125870) 1099511627776 := root129_rup_cert (43897125870 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G030082P06.g.lo = N3.frac (43897125865) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (43897125865 : Int) * 1099511627776 = (43897125865 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G030082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082P06AtanValue.lo))) = q11EdgeS004G030082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G030082P06.g.hi = N3.frac (21948562935) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (43897125870 : Int) * 549755813888 = (21948562935 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G030082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082P06AtanValue.hi))) = q11EdgeS004G030082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G030082P06.l.lo = N3.frac (537289092273) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (537289092273 : Int) * 2199023255552 = (537289092273 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P06LogValue.lo) = q11EdgeS004G030082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G030082P06.l.hi = N3.frac (134322273069) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (134322273069 : Int) * 549755813888 = (134322273069 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P06LogValue.hi) = q11EdgeS004G030082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G030082P06.a.lo = N3.frac (832465131309) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (832465131309 : Int) * 1099511627776 = (832465131309 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G030082P06AtanValue.lo = q11EdgeS004G030082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G030082P06.a.hi = N3.frac (52029070707) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (52029070707 : Int) * 68719476736 = (52029070707 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS004G030082P06AtanValue.hi = q11EdgeS004G030082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G030082P06_exact : edge (q11EdgeS004G030082X - pinnedEdge 6) q11EdgeS004G030082Y = q11EdgeS004G030082P06 := by
  rw [q11EdgeS004G030082P06U_exact]
  exact q11EdgeS004G030082P06AtU_exact

end Li2Lean.P0.Q11Data
end
