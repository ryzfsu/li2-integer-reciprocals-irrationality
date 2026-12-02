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
def q11EdgeS004G030082P04U : Rat := ((7106362238549279099899 : Rat) / 6305973962953478005000)
def q11EdgeS004G030082P04LogArgument : Rat := ((84743674561100791181693973957509855621810201 : Rat) / 39765307621447192390648531926018780025000000)
def q11EdgeS004G030082P04AtanArgument : Rat := ((7106362238549279099899 : Rat) / 5851776678550000000000)
theorem q11EdgeS004G030082P04U_exact : q11EdgeS004G030082X - pinnedEdge 4 = q11EdgeS004G030082P04U := by
  have hBridge1 : q11EdgeS004G030082X = N3.frac (11835842710764387603649) (6305973962953478005000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11835842710764387603649 : Int) * 32 - (24 : Int) * 6305973962953478005000) * (6305973962953478005000 : Int) = (7106362238549279099899 : Int) * 6305973962953478005000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G030082X - pinnedEdge 4) = N3.frac (7106362238549279099899) (6305973962953478005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G030082P04U = N3.frac (7106362238549279099899) (6305973962953478005000) := rfl
  have hInt9 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7106362238549279099899 : Int) * 6305973962953478005000 = (7106362238549279099899 : Int) * 6305973962953478005000 := rfl
  have hBridge12 : (q11EdgeS004G030082X - pinnedEdge 4) = q11EdgeS004G030082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G030082P04LogArgument_exact : q11EdgeS004G030082P04U ^ 2 + q11EdgeS004G030082Y ^ 2 = q11EdgeS004G030082P04LogArgument := by
  have hBridge1 : q11EdgeS004G030082P04U = N3.frac (7106362238549279099899) (6305973962953478005000) := rfl
  have hInt2 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7106362238549279099899 : Int) * (7106362238549279099899 : Int) * (39765307621447192390648531926018780025000000 : Int) = (50500384265479121151591473957509855621810201 : Int) * 6305973962953478005000 * 6305973962953478005000 := rfl
  have hBridge6 : (q11EdgeS004G030082P04U * q11EdgeS004G030082P04U) = N3.frac (50500384265479121151591473957509855621810201) (39765307621447192390648531926018780025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P04U ^ 2) = (q11EdgeS004G030082P04U * q11EdgeS004G030082P04U) := pow_two q11EdgeS004G030082P04U
  have hBridge8 : (q11EdgeS004G030082P04U ^ 2) = N3.frac (50500384265479121151591473957509855621810201) (39765307621447192390648531926018780025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((50500384265479121151591473957509855621810201 : Int) * 1590612304857887695625941277040751201 + (1369731611824866801204100000000000000 : Int) * 39765307621447192390648531926018780025000000) * (39765307621447192390648531926018780025000000 : Int) = (84743674561100791181693973957509855621810201 : Int) * 39765307621447192390648531926018780025000000 * 1590612304857887695625941277040751201 := rfl
  have hBridge21 : ((q11EdgeS004G030082P04U ^ 2) + (q11EdgeS004G030082Y ^ 2)) = N3.frac (84743674561100791181693973957509855621810201) (39765307621447192390648531926018780025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G030082P04LogArgument = N3.frac (84743674561100791181693973957509855621810201) (39765307621447192390648531926018780025000000) := rfl
  have hInt23 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (84743674561100791181693973957509855621810201 : Int) * 39765307621447192390648531926018780025000000 = (84743674561100791181693973957509855621810201 : Int) * 39765307621447192390648531926018780025000000 := rfl
  have hBridge26 : ((q11EdgeS004G030082P04U ^ 2) + (q11EdgeS004G030082Y ^ 2)) = q11EdgeS004G030082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G030082P04AtanArgument_exact : q11EdgeS004G030082P04U / q11EdgeS004G030082Y = q11EdgeS004G030082P04AtanArgument := by
  have hBridge1 : q11EdgeS004G030082P04U = N3.frac (7106362238549279099899) (6305973962953478005000) := rfl
  have hBridge2 : q11EdgeS004G030082Y = N3.frac (1170355335710000000) (1261194792590695601) := rfl
  have hInt3 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1170355335710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7106362238549279099899 : Int) * 1261194792590695601 * (5851776678550000000000 : Int) = (7106362238549279099899 : Int) * 6305973962953478005000 * (1170355335710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G030082P04U / q11EdgeS004G030082Y) = N3.frac (7106362238549279099899) (5851776678550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G030082P04AtanArgument = N3.frac (7106362238549279099899) (5851776678550000000000) := rfl
  have hInt10 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7106362238549279099899 : Int) * 5851776678550000000000 = (7106362238549279099899 : Int) * 5851776678550000000000 := rfl
  have hBridge13 : (q11EdgeS004G030082P04U / q11EdgeS004G030082Y) = q11EdgeS004G030082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G030082P04LogK : Int := 1
def q11EdgeS004G030082P04LogDown : Rat := ((585791115005 : Rat) / 549755813888)
def q11EdgeS004G030082P04LogUp : Rat := ((1171582230011 : Rat) / 1099511627776)
def q11EdgeS004G030082P04LogY : Rat := ((36035301117 : Rat) / 1135546928893)
theorem q11EdgeS004G030082P04LogK_exact : logRed q11EdgeS004G030082P04LogArgument = q11EdgeS004G030082P04LogK := by
  have hBridge1 : q11EdgeS004G030082P04LogArgument = N3.frac (84743674561100791181693973957509855621810201) (39765307621447192390648531926018780025000000) := rfl
  have hInt2 : (39765307621447192390648531926018780025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-18409225530060976046416988959655208780770199 : Int) * 84743674561100791181693973957509855621810201 + (39231820663697900291083728917864798010989095 : Int) * 39765307621447192390648531926018780025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G030082P04LogArgument.num = (84743674561100791181693973957509855621810201 : Int) ∧ q11EdgeS004G030082P04LogArgument.den = (39765307621447192390648531926018780025000000 : Nat) := N3.canonical hInt2 (-18409225530060976046416988959655208780770199) (39231820663697900291083728917864798010989095) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 84743674561100791181693973957509855621810201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (84743674561100791181693973957509855621810201 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 84743674561100791181693973957509855621810201 = 145 := N3.log2 hInt5 hInt6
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
  have hInt21 : (84743674561100791181693973957509855621810201 : Int) * 1 * (79530615242894384781297063852037560050000000 : Int) = (84743674561100791181693973957509855621810201 : Int) * 39765307621447192390648531926018780025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G030082P04LogArgument / pow2z (1 : Int)) = N3.frac (84743674561100791181693973957509855621810201) (79530615242894384781297063852037560050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (84743674561100791181693973957509855621810201 : Int) * 3 ≤ (4 : Int) * 79530615242894384781297063852037560050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63891437288275165580106333535620673334569397 rfl
  have hBridge42 : (q11EdgeS004G030082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (79530615242894384781297063852037560050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79530615242894384781297063852037560049999999 rfl
  have hInt45 : (2 : Int) * 79530615242894384781297063852037560050000000 ≤ (84743674561100791181693973957509855621810201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95169793197513603982487794168454446765430603 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G030082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G030082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G030082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 84743674561100791181693973957509855621810201 : Int) - (Nat.log2 39765307621447192390648531926018780025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G030082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G030082P04LogDown_exact : rdn (q11EdgeS004G030082P04LogArgument / pow2z q11EdgeS004G030082P04LogK) = q11EdgeS004G030082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G030082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G030082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G030082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P04LogArgument = N3.frac (84743674561100791181693973957509855621810201) (39765307621447192390648531926018780025000000) := rfl
  have hInt10 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79530615242894384781297063852037560050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (84743674561100791181693973957509855621810201 : Int) * 1 * (79530615242894384781297063852037560050000000 : Int) = (84743674561100791181693973957509855621810201 : Int) * 39765307621447192390648531926018780025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P04LogArgument / pow2z q11EdgeS004G030082P04LogK) = N3.frac (84743674561100791181693973957509855621810201) (79530615242894384781297063852037560050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (79530615242894384781297063852037560050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1171582230010 : Int) * 79530615242894384781297063852037560050000000 ≤ (84743674561100791181693973957509855621810201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58032153606787671076288728640991648731742976 rfl
  have hInt18 : (84743674561100791181693973957509855621810201 : Int) * 1099511627776 < ((1171582230010 : Int)+1) * 79530615242894384781297063852037560050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21498461636106713705008335211045911318257023 rfl
  have hBridge19 : (rdn (q11EdgeS004G030082P04LogArgument / pow2z q11EdgeS004G030082P04LogK)) = N3.frac (1171582230010) 1099511627776 := root129_rdn_cert (1171582230010 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G030082P04LogDown = N3.frac (585791115005) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1171582230010 : Int) * 549755813888 = (585791115005 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G030082P04LogArgument / pow2z q11EdgeS004G030082P04LogK)) = q11EdgeS004G030082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G030082P04LogUp_exact : rup (q11EdgeS004G030082P04LogArgument / pow2z q11EdgeS004G030082P04LogK) = q11EdgeS004G030082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G030082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G030082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G030082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P04LogArgument = N3.frac (84743674561100791181693973957509855621810201) (39765307621447192390648531926018780025000000) := rfl
  have hInt10 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79530615242894384781297063852037560050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (84743674561100791181693973957509855621810201 : Int) * 1 * (79530615242894384781297063852037560050000000 : Int) = (84743674561100791181693973957509855621810201 : Int) * 39765307621447192390648531926018780025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P04LogArgument / pow2z q11EdgeS004G030082P04LogK) = N3.frac (84743674561100791181693973957509855621810201) (79530615242894384781297063852037560050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (79530615242894384781297063852037560050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1171582230011 : Int)-1) * 79530615242894384781297063852037560050000000 < (84743674561100791181693973957509855621810201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58032153606787671076288728640991648731742975 rfl
  have hInt18 : (84743674561100791181693973957509855621810201 : Int) * 1099511627776 ≤ (1171582230011 : Int) * 79530615242894384781297063852037560050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21498461636106713705008335211045911318257024 rfl
  have hBridge19 : (rup (q11EdgeS004G030082P04LogArgument / pow2z q11EdgeS004G030082P04LogK)) = N3.frac (1171582230011) 1099511627776 := root129_rup_cert (1171582230011 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G030082P04LogUp = N3.frac (1171582230011) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1171582230011 : Int) * 1099511627776 = (1171582230011 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G030082P04LogArgument / pow2z q11EdgeS004G030082P04LogK)) = q11EdgeS004G030082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G030082P04LogY_exact : logCoordinate q11EdgeS004G030082P04LogDown = q11EdgeS004G030082P04LogY := by
  have hBridge1 : q11EdgeS004G030082P04LogDown = N3.frac (585791115005) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((585791115005 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (36035301117 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G030082P04LogDown - (1 : Rat)) = N3.frac (36035301117) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((585791115005 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1135546928893 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G030082P04LogDown + (1 : Rat)) = N3.frac (1135546928893) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1135546928893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1135546928893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36035301117 : Int) * 549755813888 * (1135546928893 : Int) = (36035301117 : Int) * 549755813888 * (1135546928893 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G030082P04LogDown - (1 : Rat)) / (q11EdgeS004G030082P04LogDown + (1 : Rat))) = N3.frac (36035301117) (1135546928893) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G030082P04LogDown = ((q11EdgeS004G030082P04LogDown - (1 : Rat)) / (q11EdgeS004G030082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G030082P04LogDown = N3.frac (36035301117) (1135546928893) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G030082P04LogY = N3.frac (36035301117) (1135546928893) := rfl
  have hInt23 : (1135546928893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1135546928893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36035301117 : Int) * 1135546928893 = (36035301117 : Int) * 1135546928893 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G030082P04LogDown = q11EdgeS004G030082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G030082P04LogH0 : Rat := ((1372958618535025657685746478220215030032586199344824654827039469872704326030722520169807128983265722761403279495439139827948 : Rat) / 1372497620576061374202168237716994056040142989376636600371987031444021793809921096189188428044941190853565539446241428365865)
def q11EdgeS004G030082P04LogH1 : Rat := ((1065035162542968689222837186286802805891757339339515103811207801781057859073611115192237229748479041 : Rat) / 3193174708506440777963215500452944309444987792264841299158077155056817902416776280756778633000397155)
def q11EdgeS004G030082P04LogH2 : Rat := ((165209027144096389075105371477696863661807419424304142987682002716705494368 : Rat) / 825450912440732161806110403432035967178910624215037327279970797470491531865)
def q11EdgeS004G030082P04LogH3 : Rat := ((18304309163160789916959298302538180028194563161191 : Rat) / 128029801883518755448217019698245108159275823453277)
def q11EdgeS004G030082P04LogH4 : Rat := ((14195821991240899733289140 : Rat) / 127657215944114075822339451)
def q11EdgeS004G030082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G030082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G030082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G030082P04LogP1 : Rat := ((1298542926592861447689 : Rat) / 1289466827718323998205449)
def q11EdgeS004G030082P04LogP2 : Rat := ((1686213732204353554340824692183896883440721 : Rat) / 1662724699785957862963857398678507898172413291601)
def q11EdgeS004G030082P04LogP3 : Rat := ((2189620914677712808779979306456420846227697704219807143473943769 : Rat) / 2144028344001901718976910138784509005659508114844252798129794279144133849)
def q11EdgeS004G030082P04LogP4 : Rat := ((2843316750674535363066773983502048378653126486565062230695573333905074125539520999841 : Rat) / 2764653427278303703864255844548003731121201551744451341262404463252656192568637472516691457143201)
def q11EdgeS004G030082P04LogP5 : Rat := ((3692168854651416509090489524532618475243772610777503411210509815235223261407807361542193822915351998817449 : Rat) / 3564928884613146426499138279784400145558812959419835325641524756997459204701093756335554358558288807411858544016211502249)
def q11EdgeS004G030082P04LogP6 : Rat := ((4794439749994063676039945678992837425500804519612609251775754413670664913123855421324700995838763488374987652837706630173925361 : Rat) / 4596857539883537014777639654724989172659455039702588512867069103163757493827981840974679484186605210574282158515604221508064343041674308427554801)
theorem q11EdgeS004G030082P04LogH6_exact : hsum (q11EdgeS004G030082P04LogY ^ 2) 6 0 = q11EdgeS004G030082P04LogH6 := by
  have hBridge1 : q11EdgeS004G030082P04LogY = N3.frac (36035301117) (1135546928893) := rfl
  have hInt2 : (1135546928893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1135546928893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1289466827718323998205449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (36035301117 : Int) * (36035301117 : Int) * (1289466827718323998205449 : Int) = (1298542926592861447689 : Int) * 1135546928893 * 1135546928893 := rfl
  have hBridge6 : (q11EdgeS004G030082P04LogY * q11EdgeS004G030082P04LogY) = N3.frac (1298542926592861447689) (1289466827718323998205449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P04LogY ^ 2) = (q11EdgeS004G030082P04LogY * q11EdgeS004G030082P04LogY) := pow_two q11EdgeS004G030082P04LogY
  have hBridge8 : (q11EdgeS004G030082P04LogY ^ 2) = N3.frac (1298542926592861447689) (1289466827718323998205449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G030082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G030082P04LogH5_exact : hsum (q11EdgeS004G030082P04LogY ^ 2) 5 1 = q11EdgeS004G030082P04LogH5 := by
  have hBridge1 : q11EdgeS004G030082P04LogY = N3.frac (36035301117) (1135546928893) := rfl
  have hInt2 : (1135546928893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1135546928893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1289466827718323998205449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (36035301117 : Int) * (36035301117 : Int) * (1289466827718323998205449 : Int) = (1298542926592861447689 : Int) * 1135546928893 * 1135546928893 := rfl
  have hBridge6 : (q11EdgeS004G030082P04LogY * q11EdgeS004G030082P04LogY) = N3.frac (1298542926592861447689) (1289466827718323998205449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P04LogY ^ 2) = (q11EdgeS004G030082P04LogY * q11EdgeS004G030082P04LogY) := pow_two q11EdgeS004G030082P04LogY
  have hBridge8 : (q11EdgeS004G030082P04LogY ^ 2) = N3.frac (1298542926592861447689) (1289466827718323998205449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1289466827718323998205449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1298542926592861447689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1289466827718323998205449 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G030082P04LogY ^ 2) * q11EdgeS004G030082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G030082P04LogY ^ 2) * q11EdgeS004G030082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G030082P04LogY ^ 2) * q11EdgeS004G030082P04LogH6)) = q11EdgeS004G030082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082P04LogY ^ 2) 5 0 q11EdgeS004G030082P04LogH6 q11EdgeS004G030082P04LogH5 q11EdgeS004G030082P04LogH6_exact hBridge32
theorem q11EdgeS004G030082P04LogH4_exact : hsum (q11EdgeS004G030082P04LogY ^ 2) 4 2 = q11EdgeS004G030082P04LogH4 := by
  have hBridge1 : q11EdgeS004G030082P04LogY = N3.frac (36035301117) (1135546928893) := rfl
  have hInt2 : (1135546928893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1135546928893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1289466827718323998205449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (36035301117 : Int) * (36035301117 : Int) * (1289466827718323998205449 : Int) = (1298542926592861447689 : Int) * 1135546928893 * 1135546928893 := rfl
  have hBridge6 : (q11EdgeS004G030082P04LogY * q11EdgeS004G030082P04LogY) = N3.frac (1298542926592861447689) (1289466827718323998205449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P04LogY ^ 2) = (q11EdgeS004G030082P04LogY * q11EdgeS004G030082P04LogY) := pow_two q11EdgeS004G030082P04LogY
  have hBridge8 : (q11EdgeS004G030082P04LogY ^ 2) = N3.frac (1298542926592861447689) (1289466827718323998205449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P04LogH4 = N3.frac (14195821991240899733289140) (127657215944114075822339451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1289466827718323998205449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14184135104901563980259939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1298542926592861447689 : Int) * (1 : Int) * (14184135104901563980259939 : Int) = (1298542926592861447689 : Int) * 1289466827718323998205449 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G030082P04LogY ^ 2) * q11EdgeS004G030082P04LogH5) = N3.frac (1298542926592861447689) (14184135104901563980259939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14184135104901563980259939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (127657215944114075822339451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14184135104901563980259939 + (1298542926592861447689 : Int) * 9) * (127657215944114075822339451 : Int) = (14195821991240899733289140 : Int) * 9 * 14184135104901563980259939 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G030082P04LogY ^ 2) * q11EdgeS004G030082P04LogH5)) = N3.frac (14195821991240899733289140) (127657215944114075822339451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (127657215944114075822339451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (127657215944114075822339451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14195821991240899733289140 : Int) * 127657215944114075822339451 = (14195821991240899733289140 : Int) * 127657215944114075822339451 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G030082P04LogY ^ 2) * q11EdgeS004G030082P04LogH5)) = q11EdgeS004G030082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082P04LogY ^ 2) 4 1 q11EdgeS004G030082P04LogH5 q11EdgeS004G030082P04LogH4 q11EdgeS004G030082P04LogH5_exact hBridge32
theorem q11EdgeS004G030082P04LogH3_exact : hsum (q11EdgeS004G030082P04LogY ^ 2) 3 3 = q11EdgeS004G030082P04LogH3 := by
  have hBridge1 : q11EdgeS004G030082P04LogY = N3.frac (36035301117) (1135546928893) := rfl
  have hInt2 : (1135546928893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1135546928893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1289466827718323998205449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (36035301117 : Int) * (36035301117 : Int) * (1289466827718323998205449 : Int) = (1298542926592861447689 : Int) * 1135546928893 * 1135546928893 := rfl
  have hBridge6 : (q11EdgeS004G030082P04LogY * q11EdgeS004G030082P04LogY) = N3.frac (1298542926592861447689) (1289466827718323998205449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P04LogY ^ 2) = (q11EdgeS004G030082P04LogY * q11EdgeS004G030082P04LogY) := pow_two q11EdgeS004G030082P04LogY
  have hBridge8 : (q11EdgeS004G030082P04LogY ^ 2) = N3.frac (1298542926592861447689) (1289466827718323998205449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P04LogH3 = N3.frac (18304309163160789916959298302538180028194563161191) (128029801883518755448217019698245108159275823453277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082P04LogH4 = N3.frac (14195821991240899733289140) (127657215944114075822339451) := rfl
  have hInt19 : (1289466827718323998205449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (127657215944114075822339451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18289971697645536492602431385463586879896546207611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1298542926592861447689 : Int) * (14195821991240899733289140 : Int) * (18289971697645536492602431385463586879896546207611 : Int) = (2048209359321917765266702439227592614002421940 : Int) * 1289466827718323998205449 * 127657215944114075822339451 := rfl
  have hBridge23 : ((q11EdgeS004G030082P04LogY ^ 2) * q11EdgeS004G030082P04LogH4) = N3.frac (2048209359321917765266702439227592614002421940) (18289971697645536492602431385463586879896546207611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18289971697645536492602431385463586879896546207611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (128029801883518755448217019698245108159275823453277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18289971697645536492602431385463586879896546207611 + (2048209359321917765266702439227592614002421940 : Int) * 7) * (128029801883518755448217019698245108159275823453277 : Int) = (18304309163160789916959298302538180028194563161191 : Int) * 7 * 18289971697645536492602431385463586879896546207611 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G030082P04LogY ^ 2) * q11EdgeS004G030082P04LogH4)) = N3.frac (18304309163160789916959298302538180028194563161191) (128029801883518755448217019698245108159275823453277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (128029801883518755448217019698245108159275823453277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (128029801883518755448217019698245108159275823453277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18304309163160789916959298302538180028194563161191 : Int) * 128029801883518755448217019698245108159275823453277 = (18304309163160789916959298302538180028194563161191 : Int) * 128029801883518755448217019698245108159275823453277 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G030082P04LogY ^ 2) * q11EdgeS004G030082P04LogH4)) = q11EdgeS004G030082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082P04LogY ^ 2) 3 2 q11EdgeS004G030082P04LogH4 q11EdgeS004G030082P04LogH3 q11EdgeS004G030082P04LogH4_exact hBridge32
theorem q11EdgeS004G030082P04LogH2_exact : hsum (q11EdgeS004G030082P04LogY ^ 2) 2 4 = q11EdgeS004G030082P04LogH2 := by
  have hBridge1 : q11EdgeS004G030082P04LogY = N3.frac (36035301117) (1135546928893) := rfl
  have hInt2 : (1135546928893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1135546928893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1289466827718323998205449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (36035301117 : Int) * (36035301117 : Int) * (1289466827718323998205449 : Int) = (1298542926592861447689 : Int) * 1135546928893 * 1135546928893 := rfl
  have hBridge6 : (q11EdgeS004G030082P04LogY * q11EdgeS004G030082P04LogY) = N3.frac (1298542926592861447689) (1289466827718323998205449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P04LogY ^ 2) = (q11EdgeS004G030082P04LogY * q11EdgeS004G030082P04LogY) := pow_two q11EdgeS004G030082P04LogY
  have hBridge8 : (q11EdgeS004G030082P04LogY ^ 2) = N3.frac (1298542926592861447689) (1289466827718323998205449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P04LogH2 = N3.frac (165209027144096389075105371477696863661807419424304142987682002716705494368) (825450912440732161806110403432035967178910624215037327279970797470491531865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082P04LogH3 = N3.frac (18304309163160789916959298302538180028194563161191) (128029801883518755448217019698245108159275823453277) := rfl
  have hInt19 : (1289466827718323998205449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (128029801883518755448217019698245108159275823453277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (165090182488146432361222080686407193435782124843007465455994159494098306373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1298542926592861447689 : Int) * (18304309163160789916959298302538180028194563161191 : Int) * (165090182488146432361222080686407193435782124843007465455994159494098306373 : Int) = (23768931189991342776658158257934045205058916259335506337568644521437599 : Int) * 1289466827718323998205449 * 128029801883518755448217019698245108159275823453277 := rfl
  have hBridge23 : ((q11EdgeS004G030082P04LogY ^ 2) * q11EdgeS004G030082P04LogH3) = N3.frac (23768931189991342776658158257934045205058916259335506337568644521437599) (165090182488146432361222080686407193435782124843007465455994159494098306373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (165090182488146432361222080686407193435782124843007465455994159494098306373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (825450912440732161806110403432035967178910624215037327279970797470491531865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 165090182488146432361222080686407193435782124843007465455994159494098306373 + (23768931189991342776658158257934045205058916259335506337568644521437599 : Int) * 5) * (825450912440732161806110403432035967178910624215037327279970797470491531865 : Int) = (165209027144096389075105371477696863661807419424304142987682002716705494368 : Int) * 5 * 165090182488146432361222080686407193435782124843007465455994159494098306373 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G030082P04LogY ^ 2) * q11EdgeS004G030082P04LogH3)) = N3.frac (165209027144096389075105371477696863661807419424304142987682002716705494368) (825450912440732161806110403432035967178910624215037327279970797470491531865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (825450912440732161806110403432035967178910624215037327279970797470491531865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (825450912440732161806110403432035967178910624215037327279970797470491531865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (165209027144096389075105371477696863661807419424304142987682002716705494368 : Int) * 825450912440732161806110403432035967178910624215037327279970797470491531865 = (165209027144096389075105371477696863661807419424304142987682002716705494368 : Int) * 825450912440732161806110403432035967178910624215037327279970797470491531865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G030082P04LogY ^ 2) * q11EdgeS004G030082P04LogH3)) = q11EdgeS004G030082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082P04LogY ^ 2) 2 3 q11EdgeS004G030082P04LogH3 q11EdgeS004G030082P04LogH2 q11EdgeS004G030082P04LogH3_exact hBridge32
theorem q11EdgeS004G030082P04LogH1_exact : hsum (q11EdgeS004G030082P04LogY ^ 2) 1 5 = q11EdgeS004G030082P04LogH1 := by
  have hBridge1 : q11EdgeS004G030082P04LogY = N3.frac (36035301117) (1135546928893) := rfl
  have hInt2 : (1135546928893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1135546928893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1289466827718323998205449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (36035301117 : Int) * (36035301117 : Int) * (1289466827718323998205449 : Int) = (1298542926592861447689 : Int) * 1135546928893 * 1135546928893 := rfl
  have hBridge6 : (q11EdgeS004G030082P04LogY * q11EdgeS004G030082P04LogY) = N3.frac (1298542926592861447689) (1289466827718323998205449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P04LogY ^ 2) = (q11EdgeS004G030082P04LogY * q11EdgeS004G030082P04LogY) := pow_two q11EdgeS004G030082P04LogY
  have hBridge8 : (q11EdgeS004G030082P04LogY ^ 2) = N3.frac (1298542926592861447689) (1289466827718323998205449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P04LogH1 = N3.frac (1065035162542968689222837186286802805891757339339515103811207801781057859073611115192237229748479041) (3193174708506440777963215500452944309444987792264841299158077155056817902416776280756778633000397155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082P04LogH2 = N3.frac (165209027144096389075105371477696863661807419424304142987682002716705494368) (825450912440732161806110403432035967178910624215037327279970797470491531865) := rfl
  have hInt19 : (1289466827718323998205449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (825450912440732161806110403432035967178910624215037327279970797470491531865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1064391569502146925987738500150981436481662597421613766386025718352272634138925426918926211000132385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1298542926592861447689 : Int) * (165209027144096389075105371477696863661807419424304142987682002716705494368 : Int) * (1064391569502146925987738500150981436481662597421613766386025718352272634138925426918926211000132385 : Int) = (214531013607254411699562045273789803364913972633779141727361142928408311561896091103672916115552 : Int) * 1289466827718323998205449 * 825450912440732161806110403432035967178910624215037327279970797470491531865 := rfl
  have hBridge23 : ((q11EdgeS004G030082P04LogY ^ 2) * q11EdgeS004G030082P04LogH2) = N3.frac (214531013607254411699562045273789803364913972633779141727361142928408311561896091103672916115552) (1064391569502146925987738500150981436481662597421613766386025718352272634138925426918926211000132385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1064391569502146925987738500150981436481662597421613766386025718352272634138925426918926211000132385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3193174708506440777963215500452944309444987792264841299158077155056817902416776280756778633000397155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1064391569502146925987738500150981436481662597421613766386025718352272634138925426918926211000132385 + (214531013607254411699562045273789803364913972633779141727361142928408311561896091103672916115552 : Int) * 3) * (3193174708506440777963215500452944309444987792264841299158077155056817902416776280756778633000397155 : Int) = (1065035162542968689222837186286802805891757339339515103811207801781057859073611115192237229748479041 : Int) * 3 * 1064391569502146925987738500150981436481662597421613766386025718352272634138925426918926211000132385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G030082P04LogY ^ 2) * q11EdgeS004G030082P04LogH2)) = N3.frac (1065035162542968689222837186286802805891757339339515103811207801781057859073611115192237229748479041) (3193174708506440777963215500452944309444987792264841299158077155056817902416776280756778633000397155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3193174708506440777963215500452944309444987792264841299158077155056817902416776280756778633000397155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3193174708506440777963215500452944309444987792264841299158077155056817902416776280756778633000397155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1065035162542968689222837186286802805891757339339515103811207801781057859073611115192237229748479041 : Int) * 3193174708506440777963215500452944309444987792264841299158077155056817902416776280756778633000397155 = (1065035162542968689222837186286802805891757339339515103811207801781057859073611115192237229748479041 : Int) * 3193174708506440777963215500452944309444987792264841299158077155056817902416776280756778633000397155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G030082P04LogY ^ 2) * q11EdgeS004G030082P04LogH2)) = q11EdgeS004G030082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082P04LogY ^ 2) 1 4 q11EdgeS004G030082P04LogH2 q11EdgeS004G030082P04LogH1 q11EdgeS004G030082P04LogH2_exact hBridge32
theorem q11EdgeS004G030082P04LogH0_exact : hsum (q11EdgeS004G030082P04LogY ^ 2) 0 6 = q11EdgeS004G030082P04LogH0 := by
  have hBridge1 : q11EdgeS004G030082P04LogY = N3.frac (36035301117) (1135546928893) := rfl
  have hInt2 : (1135546928893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1135546928893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1289466827718323998205449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (36035301117 : Int) * (36035301117 : Int) * (1289466827718323998205449 : Int) = (1298542926592861447689 : Int) * 1135546928893 * 1135546928893 := rfl
  have hBridge6 : (q11EdgeS004G030082P04LogY * q11EdgeS004G030082P04LogY) = N3.frac (1298542926592861447689) (1289466827718323998205449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P04LogY ^ 2) = (q11EdgeS004G030082P04LogY * q11EdgeS004G030082P04LogY) := pow_two q11EdgeS004G030082P04LogY
  have hBridge8 : (q11EdgeS004G030082P04LogY ^ 2) = N3.frac (1298542926592861447689) (1289466827718323998205449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P04LogH0 = N3.frac (1372958618535025657685746478220215030032586199344824654827039469872704326030722520169807128983265722761403279495439139827948) (1372497620576061374202168237716994056040142989376636600371987031444021793809921096189188428044941190853565539446241428365865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082P04LogH1 = N3.frac (1065035162542968689222837186286802805891757339339515103811207801781057859073611115192237229748479041) (3193174708506440777963215500452944309444987792264841299158077155056817902416776280756778633000397155) := rfl
  have hInt19 : (1289466827718323998205449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3193174708506440777963215500452944309444987792264841299158077155056817902416776280756778633000397155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1372497620576061374202168237716994056040142989376636600371987031444021793809921096189188428044941190853565539446241428365865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1298542926592861447689 : Int) * (1065035162542968689222837186286802805891757339339515103811207801781057859073611115192237229748479041 : Int) * (1372497620576061374202168237716994056040142989376636600371987031444021793809921096189188428044941190853565539446241428365865 : Int) = (460997958964283483578240503220973992443209968188054455052438428682532220801423980618700938324531907837740049197711462083 : Int) * 1289466827718323998205449 * 3193174708506440777963215500452944309444987792264841299158077155056817902416776280756778633000397155 := rfl
  have hBridge23 : ((q11EdgeS004G030082P04LogY ^ 2) * q11EdgeS004G030082P04LogH1) = N3.frac (460997958964283483578240503220973992443209968188054455052438428682532220801423980618700938324531907837740049197711462083) (1372497620576061374202168237716994056040142989376636600371987031444021793809921096189188428044941190853565539446241428365865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1372497620576061374202168237716994056040142989376636600371987031444021793809921096189188428044941190853565539446241428365865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1372497620576061374202168237716994056040142989376636600371987031444021793809921096189188428044941190853565539446241428365865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1372497620576061374202168237716994056040142989376636600371987031444021793809921096189188428044941190853565539446241428365865 + (460997958964283483578240503220973992443209968188054455052438428682532220801423980618700938324531907837740049197711462083 : Int) * 1) * (1372497620576061374202168237716994056040142989376636600371987031444021793809921096189188428044941190853565539446241428365865 : Int) = (1372958618535025657685746478220215030032586199344824654827039469872704326030722520169807128983265722761403279495439139827948 : Int) * 1 * 1372497620576061374202168237716994056040142989376636600371987031444021793809921096189188428044941190853565539446241428365865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G030082P04LogY ^ 2) * q11EdgeS004G030082P04LogH1)) = N3.frac (1372958618535025657685746478220215030032586199344824654827039469872704326030722520169807128983265722761403279495439139827948) (1372497620576061374202168237716994056040142989376636600371987031444021793809921096189188428044941190853565539446241428365865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1372497620576061374202168237716994056040142989376636600371987031444021793809921096189188428044941190853565539446241428365865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1372497620576061374202168237716994056040142989376636600371987031444021793809921096189188428044941190853565539446241428365865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1372958618535025657685746478220215030032586199344824654827039469872704326030722520169807128983265722761403279495439139827948 : Int) * 1372497620576061374202168237716994056040142989376636600371987031444021793809921096189188428044941190853565539446241428365865 = (1372958618535025657685746478220215030032586199344824654827039469872704326030722520169807128983265722761403279495439139827948 : Int) * 1372497620576061374202168237716994056040142989376636600371987031444021793809921096189188428044941190853565539446241428365865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G030082P04LogY ^ 2) * q11EdgeS004G030082P04LogH1)) = q11EdgeS004G030082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082P04LogY ^ 2) 0 5 q11EdgeS004G030082P04LogH1 q11EdgeS004G030082P04LogH0 q11EdgeS004G030082P04LogH1_exact hBridge32
theorem q11EdgeS004G030082P04LogP0_exact : (q11EdgeS004G030082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G030082P04LogP0 := by
  have hBridge1 : q11EdgeS004G030082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G030082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G030082P04LogP1_exact : (q11EdgeS004G030082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G030082P04LogP1 := by
  have hBridge1 : q11EdgeS004G030082P04LogP1 = N3.frac (1298542926592861447689) (1289466827718323998205449) := rfl
  have hBridge2 : q11EdgeS004G030082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G030082P04LogY = N3.frac (36035301117) (1135546928893) := rfl
  have hInt4 : (1135546928893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1135546928893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1289466827718323998205449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (36035301117 : Int) * (36035301117 : Int) * (1289466827718323998205449 : Int) = (1298542926592861447689 : Int) * 1135546928893 * 1135546928893 := rfl
  have hBridge8 : (q11EdgeS004G030082P04LogY * q11EdgeS004G030082P04LogY) = N3.frac (1298542926592861447689) (1289466827718323998205449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P04LogY ^ 2) = (q11EdgeS004G030082P04LogY * q11EdgeS004G030082P04LogY) := pow_two q11EdgeS004G030082P04LogY
  have hBridge10 : (q11EdgeS004G030082P04LogY ^ 2) = N3.frac (1298542926592861447689) (1289466827718323998205449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1289466827718323998205449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1289466827718323998205449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1298542926592861447689 : Int) * (1289466827718323998205449 : Int) = (1298542926592861447689 : Int) * 1 * 1289466827718323998205449 := rfl
  have hBridge15 : (q11EdgeS004G030082P04LogP0 * (q11EdgeS004G030082P04LogY ^ 2)) = N3.frac (1298542926592861447689) (1289466827718323998205449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1289466827718323998205449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1289466827718323998205449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1298542926592861447689 : Int) * 1289466827718323998205449 = (1298542926592861447689 : Int) * 1289466827718323998205449 := rfl
  have hBridge19 : (q11EdgeS004G030082P04LogP0 * (q11EdgeS004G030082P04LogY ^ 2)) = q11EdgeS004G030082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P04LogY ^ 2) 0 q11EdgeS004G030082P04LogP0 q11EdgeS004G030082P04LogP1 q11EdgeS004G030082P04LogP0_exact hBridge19
theorem q11EdgeS004G030082P04LogP2_exact : (q11EdgeS004G030082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G030082P04LogP2 := by
  have hBridge1 : q11EdgeS004G030082P04LogP2 = N3.frac (1686213732204353554340824692183896883440721) (1662724699785957862963857398678507898172413291601) := rfl
  have hBridge2 : q11EdgeS004G030082P04LogP1 = N3.frac (1298542926592861447689) (1289466827718323998205449) := rfl
  have hBridge3 : q11EdgeS004G030082P04LogY = N3.frac (36035301117) (1135546928893) := rfl
  have hInt4 : (1135546928893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1135546928893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1289466827718323998205449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (36035301117 : Int) * (36035301117 : Int) * (1289466827718323998205449 : Int) = (1298542926592861447689 : Int) * 1135546928893 * 1135546928893 := rfl
  have hBridge8 : (q11EdgeS004G030082P04LogY * q11EdgeS004G030082P04LogY) = N3.frac (1298542926592861447689) (1289466827718323998205449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P04LogY ^ 2) = (q11EdgeS004G030082P04LogY * q11EdgeS004G030082P04LogY) := pow_two q11EdgeS004G030082P04LogY
  have hBridge10 : (q11EdgeS004G030082P04LogY ^ 2) = N3.frac (1298542926592861447689) (1289466827718323998205449) := hBridge9.trans hBridge8
  have hInt11 : (1289466827718323998205449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1289466827718323998205449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1662724699785957862963857398678507898172413291601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1298542926592861447689 : Int) * (1298542926592861447689 : Int) * (1662724699785957862963857398678507898172413291601 : Int) = (1686213732204353554340824692183896883440721 : Int) * 1289466827718323998205449 * 1289466827718323998205449 := rfl
  have hBridge15 : (q11EdgeS004G030082P04LogP1 * (q11EdgeS004G030082P04LogY ^ 2)) = N3.frac (1686213732204353554340824692183896883440721) (1662724699785957862963857398678507898172413291601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1662724699785957862963857398678507898172413291601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1662724699785957862963857398678507898172413291601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1686213732204353554340824692183896883440721 : Int) * 1662724699785957862963857398678507898172413291601 = (1686213732204353554340824692183896883440721 : Int) * 1662724699785957862963857398678507898172413291601 := rfl
  have hBridge19 : (q11EdgeS004G030082P04LogP1 * (q11EdgeS004G030082P04LogY ^ 2)) = q11EdgeS004G030082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P04LogY ^ 2) 1 q11EdgeS004G030082P04LogP1 q11EdgeS004G030082P04LogP2 q11EdgeS004G030082P04LogP1_exact hBridge19
theorem q11EdgeS004G030082P04LogP3_exact : (q11EdgeS004G030082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G030082P04LogP3 := by
  have hBridge1 : q11EdgeS004G030082P04LogP3 = N3.frac (2189620914677712808779979306456420846227697704219807143473943769) (2144028344001901718976910138784509005659508114844252798129794279144133849) := rfl
  have hBridge2 : q11EdgeS004G030082P04LogP2 = N3.frac (1686213732204353554340824692183896883440721) (1662724699785957862963857398678507898172413291601) := rfl
  have hBridge3 : q11EdgeS004G030082P04LogY = N3.frac (36035301117) (1135546928893) := rfl
  have hInt4 : (1135546928893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1135546928893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1289466827718323998205449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (36035301117 : Int) * (36035301117 : Int) * (1289466827718323998205449 : Int) = (1298542926592861447689 : Int) * 1135546928893 * 1135546928893 := rfl
  have hBridge8 : (q11EdgeS004G030082P04LogY * q11EdgeS004G030082P04LogY) = N3.frac (1298542926592861447689) (1289466827718323998205449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P04LogY ^ 2) = (q11EdgeS004G030082P04LogY * q11EdgeS004G030082P04LogY) := pow_two q11EdgeS004G030082P04LogY
  have hBridge10 : (q11EdgeS004G030082P04LogY ^ 2) = N3.frac (1298542926592861447689) (1289466827718323998205449) := hBridge9.trans hBridge8
  have hInt11 : (1662724699785957862963857398678507898172413291601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1289466827718323998205449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2144028344001901718976910138784509005659508114844252798129794279144133849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1686213732204353554340824692183896883440721 : Int) * (1298542926592861447689 : Int) * (2144028344001901718976910138784509005659508114844252798129794279144133849 : Int) = (2189620914677712808779979306456420846227697704219807143473943769 : Int) * 1662724699785957862963857398678507898172413291601 * 1289466827718323998205449 := rfl
  have hBridge15 : (q11EdgeS004G030082P04LogP2 * (q11EdgeS004G030082P04LogY ^ 2)) = N3.frac (2189620914677712808779979306456420846227697704219807143473943769) (2144028344001901718976910138784509005659508114844252798129794279144133849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2144028344001901718976910138784509005659508114844252798129794279144133849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2144028344001901718976910138784509005659508114844252798129794279144133849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2189620914677712808779979306456420846227697704219807143473943769 : Int) * 2144028344001901718976910138784509005659508114844252798129794279144133849 = (2189620914677712808779979306456420846227697704219807143473943769 : Int) * 2144028344001901718976910138784509005659508114844252798129794279144133849 := rfl
  have hBridge19 : (q11EdgeS004G030082P04LogP2 * (q11EdgeS004G030082P04LogY ^ 2)) = q11EdgeS004G030082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P04LogY ^ 2) 2 q11EdgeS004G030082P04LogP2 q11EdgeS004G030082P04LogP3 q11EdgeS004G030082P04LogP2_exact hBridge19
theorem q11EdgeS004G030082P04LogP4_exact : (q11EdgeS004G030082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G030082P04LogP4 := by
  have hBridge1 : q11EdgeS004G030082P04LogP4 = N3.frac (2843316750674535363066773983502048378653126486565062230695573333905074125539520999841) (2764653427278303703864255844548003731121201551744451341262404463252656192568637472516691457143201) := rfl
  have hBridge2 : q11EdgeS004G030082P04LogP3 = N3.frac (2189620914677712808779979306456420846227697704219807143473943769) (2144028344001901718976910138784509005659508114844252798129794279144133849) := rfl
  have hBridge3 : q11EdgeS004G030082P04LogY = N3.frac (36035301117) (1135546928893) := rfl
  have hInt4 : (1135546928893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1135546928893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1289466827718323998205449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (36035301117 : Int) * (36035301117 : Int) * (1289466827718323998205449 : Int) = (1298542926592861447689 : Int) * 1135546928893 * 1135546928893 := rfl
  have hBridge8 : (q11EdgeS004G030082P04LogY * q11EdgeS004G030082P04LogY) = N3.frac (1298542926592861447689) (1289466827718323998205449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P04LogY ^ 2) = (q11EdgeS004G030082P04LogY * q11EdgeS004G030082P04LogY) := pow_two q11EdgeS004G030082P04LogY
  have hBridge10 : (q11EdgeS004G030082P04LogY ^ 2) = N3.frac (1298542926592861447689) (1289466827718323998205449) := hBridge9.trans hBridge8
  have hInt11 : (2144028344001901718976910138784509005659508114844252798129794279144133849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1289466827718323998205449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2764653427278303703864255844548003731121201551744451341262404463252656192568637472516691457143201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2189620914677712808779979306456420846227697704219807143473943769 : Int) * (1298542926592861447689 : Int) * (2764653427278303703864255844548003731121201551744451341262404463252656192568637472516691457143201 : Int) = (2843316750674535363066773983502048378653126486565062230695573333905074125539520999841 : Int) * 2144028344001901718976910138784509005659508114844252798129794279144133849 * 1289466827718323998205449 := rfl
  have hBridge15 : (q11EdgeS004G030082P04LogP3 * (q11EdgeS004G030082P04LogY ^ 2)) = N3.frac (2843316750674535363066773983502048378653126486565062230695573333905074125539520999841) (2764653427278303703864255844548003731121201551744451341262404463252656192568637472516691457143201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2764653427278303703864255844548003731121201551744451341262404463252656192568637472516691457143201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2764653427278303703864255844548003731121201551744451341262404463252656192568637472516691457143201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2843316750674535363066773983502048378653126486565062230695573333905074125539520999841 : Int) * 2764653427278303703864255844548003731121201551744451341262404463252656192568637472516691457143201 = (2843316750674535363066773983502048378653126486565062230695573333905074125539520999841 : Int) * 2764653427278303703864255844548003731121201551744451341262404463252656192568637472516691457143201 := rfl
  have hBridge19 : (q11EdgeS004G030082P04LogP3 * (q11EdgeS004G030082P04LogY ^ 2)) = q11EdgeS004G030082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P04LogY ^ 2) 3 q11EdgeS004G030082P04LogP3 q11EdgeS004G030082P04LogP4 q11EdgeS004G030082P04LogP3_exact hBridge19
theorem q11EdgeS004G030082P04LogP5_exact : (q11EdgeS004G030082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G030082P04LogP5 := by
  have hBridge1 : q11EdgeS004G030082P04LogP5 = N3.frac (3692168854651416509090489524532618475243772610777503411210509815235223261407807361542193822915351998817449) (3564928884613146426499138279784400145558812959419835325641524756997459204701093756335554358558288807411858544016211502249) := rfl
  have hBridge2 : q11EdgeS004G030082P04LogP4 = N3.frac (2843316750674535363066773983502048378653126486565062230695573333905074125539520999841) (2764653427278303703864255844548003731121201551744451341262404463252656192568637472516691457143201) := rfl
  have hBridge3 : q11EdgeS004G030082P04LogY = N3.frac (36035301117) (1135546928893) := rfl
  have hInt4 : (1135546928893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1135546928893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1289466827718323998205449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (36035301117 : Int) * (36035301117 : Int) * (1289466827718323998205449 : Int) = (1298542926592861447689 : Int) * 1135546928893 * 1135546928893 := rfl
  have hBridge8 : (q11EdgeS004G030082P04LogY * q11EdgeS004G030082P04LogY) = N3.frac (1298542926592861447689) (1289466827718323998205449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P04LogY ^ 2) = (q11EdgeS004G030082P04LogY * q11EdgeS004G030082P04LogY) := pow_two q11EdgeS004G030082P04LogY
  have hBridge10 : (q11EdgeS004G030082P04LogY ^ 2) = N3.frac (1298542926592861447689) (1289466827718323998205449) := hBridge9.trans hBridge8
  have hInt11 : (2764653427278303703864255844548003731121201551744451341262404463252656192568637472516691457143201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1289466827718323998205449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3564928884613146426499138279784400145558812959419835325641524756997459204701093756335554358558288807411858544016211502249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2843316750674535363066773983502048378653126486565062230695573333905074125539520999841 : Int) * (1298542926592861447689 : Int) * (3564928884613146426499138279784400145558812959419835325641524756997459204701093756335554358558288807411858544016211502249 : Int) = (3692168854651416509090489524532618475243772610777503411210509815235223261407807361542193822915351998817449 : Int) * 2764653427278303703864255844548003731121201551744451341262404463252656192568637472516691457143201 * 1289466827718323998205449 := rfl
  have hBridge15 : (q11EdgeS004G030082P04LogP4 * (q11EdgeS004G030082P04LogY ^ 2)) = N3.frac (3692168854651416509090489524532618475243772610777503411210509815235223261407807361542193822915351998817449) (3564928884613146426499138279784400145558812959419835325641524756997459204701093756335554358558288807411858544016211502249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3564928884613146426499138279784400145558812959419835325641524756997459204701093756335554358558288807411858544016211502249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3564928884613146426499138279784400145558812959419835325641524756997459204701093756335554358558288807411858544016211502249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3692168854651416509090489524532618475243772610777503411210509815235223261407807361542193822915351998817449 : Int) * 3564928884613146426499138279784400145558812959419835325641524756997459204701093756335554358558288807411858544016211502249 = (3692168854651416509090489524532618475243772610777503411210509815235223261407807361542193822915351998817449 : Int) * 3564928884613146426499138279784400145558812959419835325641524756997459204701093756335554358558288807411858544016211502249 := rfl
  have hBridge19 : (q11EdgeS004G030082P04LogP4 * (q11EdgeS004G030082P04LogY ^ 2)) = q11EdgeS004G030082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P04LogY ^ 2) 4 q11EdgeS004G030082P04LogP4 q11EdgeS004G030082P04LogP5 q11EdgeS004G030082P04LogP4_exact hBridge19
theorem q11EdgeS004G030082P04LogP6_exact : (q11EdgeS004G030082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G030082P04LogP6 := by
  have hBridge1 : q11EdgeS004G030082P04LogP6 = N3.frac (4794439749994063676039945678992837425500804519612609251775754413670664913123855421324700995838763488374987652837706630173925361) (4596857539883537014777639654724989172659455039702588512867069103163757493827981840974679484186605210574282158515604221508064343041674308427554801) := rfl
  have hBridge2 : q11EdgeS004G030082P04LogP5 = N3.frac (3692168854651416509090489524532618475243772610777503411210509815235223261407807361542193822915351998817449) (3564928884613146426499138279784400145558812959419835325641524756997459204701093756335554358558288807411858544016211502249) := rfl
  have hBridge3 : q11EdgeS004G030082P04LogY = N3.frac (36035301117) (1135546928893) := rfl
  have hInt4 : (1135546928893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1135546928893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1289466827718323998205449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (36035301117 : Int) * (36035301117 : Int) * (1289466827718323998205449 : Int) = (1298542926592861447689 : Int) * 1135546928893 * 1135546928893 := rfl
  have hBridge8 : (q11EdgeS004G030082P04LogY * q11EdgeS004G030082P04LogY) = N3.frac (1298542926592861447689) (1289466827718323998205449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P04LogY ^ 2) = (q11EdgeS004G030082P04LogY * q11EdgeS004G030082P04LogY) := pow_two q11EdgeS004G030082P04LogY
  have hBridge10 : (q11EdgeS004G030082P04LogY ^ 2) = N3.frac (1298542926592861447689) (1289466827718323998205449) := hBridge9.trans hBridge8
  have hInt11 : (3564928884613146426499138279784400145558812959419835325641524756997459204701093756335554358558288807411858544016211502249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1289466827718323998205449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4596857539883537014777639654724989172659455039702588512867069103163757493827981840974679484186605210574282158515604221508064343041674308427554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3692168854651416509090489524532618475243772610777503411210509815235223261407807361542193822915351998817449 : Int) * (1298542926592861447689 : Int) * (4596857539883537014777639654724989172659455039702588512867069103163757493827981840974679484186605210574282158515604221508064343041674308427554801 : Int) = (4794439749994063676039945678992837425500804519612609251775754413670664913123855421324700995838763488374987652837706630173925361 : Int) * 3564928884613146426499138279784400145558812959419835325641524756997459204701093756335554358558288807411858544016211502249 * 1289466827718323998205449 := rfl
  have hBridge15 : (q11EdgeS004G030082P04LogP5 * (q11EdgeS004G030082P04LogY ^ 2)) = N3.frac (4794439749994063676039945678992837425500804519612609251775754413670664913123855421324700995838763488374987652837706630173925361) (4596857539883537014777639654724989172659455039702588512867069103163757493827981840974679484186605210574282158515604221508064343041674308427554801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4596857539883537014777639654724989172659455039702588512867069103163757493827981840974679484186605210574282158515604221508064343041674308427554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4596857539883537014777639654724989172659455039702588512867069103163757493827981840974679484186605210574282158515604221508064343041674308427554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4794439749994063676039945678992837425500804519612609251775754413670664913123855421324700995838763488374987652837706630173925361 : Int) * 4596857539883537014777639654724989172659455039702588512867069103163757493827981840974679484186605210574282158515604221508064343041674308427554801 = (4794439749994063676039945678992837425500804519612609251775754413670664913123855421324700995838763488374987652837706630173925361 : Int) * 4596857539883537014777639654724989172659455039702588512867069103163757493827981840974679484186605210574282158515604221508064343041674308427554801 := rfl
  have hBridge19 : (q11EdgeS004G030082P04LogP5 * (q11EdgeS004G030082P04LogY ^ 2)) = q11EdgeS004G030082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P04LogY ^ 2) 5 q11EdgeS004G030082P04LogP5 q11EdgeS004G030082P04LogP6 q11EdgeS004G030082P04LogP5_exact hBridge19
def q11EdgeS004G030082P04LogPositive : QI := ⟨((207982586701 : Rat) / 274877906944), ((415965173403 : Rat) / 549755813888)⟩
theorem q11EdgeS004G030082P04LogPositive_exact : logPos q11EdgeS004G030082P04LogArgument q11EdgeS004G030082P04LogK = q11EdgeS004G030082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G030082P04LogArgument q11EdgeS004G030082P04LogK q11EdgeS004G030082P04LogDown q11EdgeS004G030082P04LogUp q11EdgeS004G030082P04LogY q11EdgeS004G030082P04LogH0 q11EdgeS004G030082P04LogP6 q11EdgeS004G030082P04LogPositive
    q11EdgeS004G030082P04LogDown_exact q11EdgeS004G030082P04LogUp_exact q11EdgeS004G030082P04LogY_exact q11EdgeS004G030082P04LogH0_exact q11EdgeS004G030082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082P04LogDown = N3.frac (585791115005) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G030082P04LogUp = N3.frac (1171582230011) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G030082P04LogY = N3.frac (36035301117) (1135546928893) := rfl
  have hBridge7 : q11EdgeS004G030082P04LogH0 = N3.frac (1372958618535025657685746478220215030032586199344824654827039469872704326030722520169807128983265722761403279495439139827948) (1372497620576061374202168237716994056040142989376636600371987031444021793809921096189188428044941190853565539446241428365865) := rfl
  have hBridge8 : q11EdgeS004G030082P04LogP6 = N3.frac (4794439749994063676039945678992837425500804519612609251775754413670664913123855421324700995838763488374987652837706630173925361) (4596857539883537014777639654724989172659455039702588512867069103163757493827981840974679484186605210574282158515604221508064343041674308427554801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (585791115005 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 585791115004 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G030082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1135546928893 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1135546928892 rfl
  have hInt15 : (0 : Int) * 1135546928893 ≤ (36035301117 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36035301117 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G030082P04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1135546928893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1372497620576061374202168237716994056040142989376636600371987031444021793809921096189188428044941190853565539446241428365865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1558535457958096458989153400441242570011919908311224016038110014944282771005416778572284965176527281458560529597076301852683656343437445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (36035301117 : Int) * (1372958618535025657685746478220215030032586199344824654827039469872704326030722520169807128983265722761403279495439139827948 : Int) * (1558535457958096458989153400441242570011919908311224016038110014944282771005416778572284965176527281458560529597076301852683656343437445 : Int) = (49474977240089986986026839701587730843713442015649344552257954850506950047625627407392105864725238373731807922089461231847573752217916 : Int) * 1135546928893 * 1372497620576061374202168237716994056040142989376636600371987031444021793809921096189188428044941190853565539446241428365865 := rfl
  have hBridge21 : (q11EdgeS004G030082P04LogY * q11EdgeS004G030082P04LogH0) = N3.frac (49474977240089986986026839701587730843713442015649344552257954850506950047625627407392105864725238373731807922089461231847573752217916) (1558535457958096458989153400441242570011919908311224016038110014944282771005416778572284965176527281458560529597076301852683656343437445) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1558535457958096458989153400441242570011919908311224016038110014944282771005416778572284965176527281458560529597076301852683656343437445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1558535457958096458989153400441242570011919908311224016038110014944282771005416778572284965176527281458560529597076301852683656343437445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (49474977240089986986026839701587730843713442015649344552257954850506950047625627407392105864725238373731807922089461231847573752217916 : Int) * (1558535457958096458989153400441242570011919908311224016038110014944282771005416778572284965176527281458560529597076301852683656343437445 : Int) = (98949954480179973972053679403175461687426884031298689104515909701013900095251254814784211729450476747463615844178922463695147504435832 : Int) * 1 * 1558535457958096458989153400441242570011919908311224016038110014944282771005416778572284965176527281458560529597076301852683656343437445 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G030082P04LogY * q11EdgeS004G030082P04LogH0)) = N3.frac (98949954480179973972053679403175461687426884031298689104515909701013900095251254814784211729450476747463615844178922463695147504435832) (1558535457958096458989153400441242570011919908311224016038110014944282771005416778572284965176527281458560529597076301852683656343437445) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1135546928893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4596857539883537014777639654724989172659455039702588512867069103163757493827981840974679484186605210574282158515604221508064343041674308427554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5219947461973381718021037867210374351516121091673285769888700334451612612178579181946969598043112904995057673950437381351748561774012895247649522253007765293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36035301117 : Int) * (4794439749994063676039945678992837425500804519612609251775754413670664913123855421324700995838763488374987652837706630173925361 : Int) * (5219947461973381718021037867210374351516121091673285769888700334451612612178579181946969598043112904995057673950437381351748561774012895247649522253007765293 : Int) = (172769080078350283528571380662829917914148545389994906577799377256464191414024775223408503415039606284538009081163817950024758465517928237 : Int) * 1135546928893 * 4596857539883537014777639654724989172659455039702588512867069103163757493827981840974679484186605210574282158515604221508064343041674308427554801 := rfl
  have hBridge31 : (q11EdgeS004G030082P04LogY * q11EdgeS004G030082P04LogP6) = N3.frac (172769080078350283528571380662829917914148545389994906577799377256464191414024775223408503415039606284538009081163817950024758465517928237) (5219947461973381718021037867210374351516121091673285769888700334451612612178579181946969598043112904995057673950437381351748561774012895247649522253007765293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1135546928893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1135546928893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1289466827718323998205449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (36035301117 : Int) * (36035301117 : Int) * (1289466827718323998205449 : Int) = (1298542926592861447689 : Int) * 1135546928893 * 1135546928893 := rfl
  have hBridge36 : (q11EdgeS004G030082P04LogY * q11EdgeS004G030082P04LogY) = N3.frac (1298542926592861447689) (1289466827718323998205449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G030082P04LogY ^ 2) = (q11EdgeS004G030082P04LogY * q11EdgeS004G030082P04LogY) := pow_two q11EdgeS004G030082P04LogY
  have hBridge38 : (q11EdgeS004G030082P04LogY ^ 2) = N3.frac (1298542926592861447689) (1289466827718323998205449) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1289466827718323998205449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1289466827718323998205449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1289466827718323998205449 - (1298542926592861447689 : Int) * 1) * (1289466827718323998205449 : Int) = (1288168284791731136757760 : Int) * 1 * 1289466827718323998205449 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G030082P04LogY ^ 2)) = N3.frac (1288168284791731136757760) (1289466827718323998205449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (5219947461973381718021037867210374351516121091673285769888700334451612612178579181946969598043112904995057673950437381351748561774012895247649522253007765293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1289466827718323998205449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5214690773155782621529802308972850104969437635740674366441283942972050037804324431885180504831187420679288246279325114273587522178587539128070862092443320320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1288168284791731136757760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (172769080078350283528571380662829917914148545389994906577799377256464191414024775223408503415039606284538009081163817950024758465517928237 : Int) * 1289466827718323998205449 * (5214690773155782621529802308972850104969437635740674366441283942972050037804324431885180504831187420679288246279325114273587522178587539128070862092443320320 : Int) = (172769080078350283528571380662829917914148545389994906577799377256464191414024775223408503415039606284538009081163817950024758465517928237 : Int) * 5219947461973381718021037867210374351516121091673285769888700334451612612178579181946969598043112904995057673950437381351748561774012895247649522253007765293 * (1288168284791731136757760 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G030082P04LogY * q11EdgeS004G030082P04LogP6) / ((1 : Rat) - (q11EdgeS004G030082P04LogY ^ 2))) = N3.frac (172769080078350283528571380662829917914148545389994906577799377256464191414024775223408503415039606284538009081163817950024758465517928237) (5214690773155782621529802308972850104969437635740674366441283942972050037804324431885180504831187420679288246279325114273587522178587539128070862092443320320) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5214690773155782621529802308972850104969437635740674366441283942972050037804324431885180504831187420679288246279325114273587522178587539128070862092443320320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2607345386577891310764901154486425052484718817870337183220641971486025018902162215942590252415593710339644123139662557136793761089293769564035431046221660160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (172769080078350283528571380662829917914148545389994906577799377256464191414024775223408503415039606284538009081163817950024758465517928237 : Int) * (2607345386577891310764901154486425052484718817870337183220641971486025018902162215942590252415593710339644123139662557136793761089293769564035431046221660160 : Int) = (172769080078350283528571380662829917914148545389994906577799377256464191414024775223408503415039606284538009081163817950024758465517928237 : Int) * 1 * 5214690773155782621529802308972850104969437635740674366441283942972050037804324431885180504831187420679288246279325114273587522178587539128070862092443320320 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G030082P04LogY * q11EdgeS004G030082P04LogP6) / ((1 : Rat) - (q11EdgeS004G030082P04LogY ^ 2)))) = N3.frac (172769080078350283528571380662829917914148545389994906577799377256464191414024775223408503415039606284538009081163817950024758465517928237) (2607345386577891310764901154486425052484718817870337183220641971486025018902162215942590252415593710339644123139662557136793761089293769564035431046221660160) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G030082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G030082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G030082P04LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G030082P04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1171582230011 : Int) * 549755813888 - (585791115005 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G030082P04LogUp - q11EdgeS004G030082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1171582230010 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (585791115005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1171582230010 : Int) = (1 : Int) * 1099511627776 * (585791115005 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G030082P04LogUp - q11EdgeS004G030082P04LogDown) / q11EdgeS004G030082P04LogDown) = N3.frac (1) (1171582230010) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1558535457958096458989153400441242570011919908311224016038110014944282771005416778572284965176527281458560529597076301852683656343437445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2607345386577891310764901154486425052484718817870337183220641971486025018902162215942590252415593710339644123139662557136793761089293769564035431046221660160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (200765594766497630928897388895454729041323348976015963107989431804423926455466490627579449436000715696152597481754016899533119603875620256430728190559067832320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((98949954480179973972053679403175461687426884031298689104515909701013900095251254814784211729450476747463615844178922463695147504435832 : Int) * 2607345386577891310764901154486425052484718817870337183220641971486025018902162215942590252415593710339644123139662557136793761089293769564035431046221660160 - (172769080078350283528571380662829917914148545389994906577799377256464191414024775223408503415039606284538009081163817950024758465517928237 : Int) * 1558535457958096458989153400441242570011919908311224016038110014944282771005416778572284965176527281458560529597076301852683656343437445) * (200765594766497630928897388895454729041323348976015963107989431804423926455466490627579449436000715696152597481754016899533119603875620256430728190559067832320 : Int) = (12746419314295330889243435827659062923971977686134719950062434242354404925443685618537396558113198036861079463597002405107037027894214645149740526297764331383 : Int) * 1558535457958096458989153400441242570011919908311224016038110014944282771005416778572284965176527281458560529597076301852683656343437445 * 2607345386577891310764901154486425052484718817870337183220641971486025018902162215942590252415593710339644123139662557136793761089293769564035431046221660160 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G030082P04LogY * q11EdgeS004G030082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G030082P04LogY * q11EdgeS004G030082P04LogP6) / ((1 : Rat) - (q11EdgeS004G030082P04LogY ^ 2))))) = N3.frac (12746419314295330889243435827659062923971977686134719950062434242354404925443685618537396558113198036861079463597002405107037027894214645149740526297764331383) (200765594766497630928897388895454729041323348976015963107989431804423926455466490627579449436000715696152597481754016899533119603875620256430728190559067832320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G030082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (200765594766497630928897388895454729041323348976015963107989431804423926455466490627579449436000715696152597481754016899533119603875620256430728190559067832320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (19146499134683383076562632455392334846622786424256893454359954052393334050699853003271050399398871965041408298659707727387725792300760293620179003768832000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((12746419314295330889243435827659062923971977686134719950062434242354404925443685618537396558113198036861079463597002405107037027894214645149740526297764331383 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 200765594766497630928897388895454729041323348976015963107989431804423926455466490627579449436000715696152597481754016899533119603875620256430728190559067832320) * (19146499134683383076562632455392334846622786424256893454359954052393334050699853003271050399398871965041408298659707727387725792300760293620179003768832000000000000000000000 : Int) = (14486935165418021710024260832384656975587667333123757441985251707251316113383470088013149101845244400770465483404685537916161556493285899741838387851732426020960105245925319 : Int) * 200765594766497630928897388895454729041323348976015963107989431804423926455466490627579449436000715696152597481754016899533119603875620256430728190559067832320 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G030082P04LogY * q11EdgeS004G030082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G030082P04LogY * q11EdgeS004G030082P04LogP6) / ((1 : Rat) - (q11EdgeS004G030082P04LogY ^ 2))))) + ((q11EdgeS004G030082P04LogK : Rat) * L2.lo)) = N3.frac (14486935165418021710024260832384656975587667333123757441985251707251316113383470088013149101845244400770465483404685537916161556493285899741838387851732426020960105245925319) (19146499134683383076562632455392334846622786424256893454359954052393334050699853003271050399398871965041408298659707727387725792300760293620179003768832000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1558535457958096458989153400441242570011919908311224016038110014944282771005416778572284965176527281458560529597076301852683656343437445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2607345386577891310764901154486425052484718817870337183220641971486025018902162215942590252415593710339644123139662557136793761089293769564035431046221660160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (200765594766497630928897388895454729041323348976015963107989431804423926455466490627579449436000715696152597481754016899533119603875620256430728190559067832320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((98949954480179973972053679403175461687426884031298689104515909701013900095251254814784211729450476747463615844178922463695147504435832 : Int) * 2607345386577891310764901154486425052484718817870337183220641971486025018902162215942590252415593710339644123139662557136793761089293769564035431046221660160 + (172769080078350283528571380662829917914148545389994906577799377256464191414024775223408503415039606284538009081163817950024758465517928237 : Int) * 1558535457958096458989153400441242570011919908311224016038110014944282771005416778572284965176527281458560529597076301852683656343437445) * (200765594766497630928897388895454729041323348976015963107989431804423926455466490627579449436000715696152597481754016899533119603875620256430728190559067832320 : Int) = (12746419314295330915849874159725006587371970308210527308841310232413620538424789716032882035873013421265988989513101772925890426393442609453553329987525279881 : Int) * 1558535457958096458989153400441242570011919908311224016038110014944282771005416778572284965176527281458560529597076301852683656343437445 * 2607345386577891310764901154486425052484718817870337183220641971486025018902162215942590252415593710339644123139662557136793761089293769564035431046221660160 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G030082P04LogY * q11EdgeS004G030082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G030082P04LogY * q11EdgeS004G030082P04LogP6) / ((1 : Rat) - (q11EdgeS004G030082P04LogY ^ 2))))) = N3.frac (12746419314295330915849874159725006587371970308210527308841310232413620538424789716032882035873013421265988989513101772925890426393442609453553329987525279881) (200765594766497630928897388895454729041323348976015963107989431804423926455466490627579449436000715696152597481754016899533119603875620256430728190559067832320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (200765594766497630928897388895454729041323348976015963107989431804423926455466490627579449436000715696152597481754016899533119603875620256430728190559067832320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1171582230010 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (200765594766497630928897388895454729041323348976015963107989431804423926455466490627579449436000715696152597481754016899533119603875620256430728190559067832320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((12746419314295330915849874159725006587371970308210527308841310232413620538424789716032882035873013421265988989513101772925890426393442609453553329987525279881 : Int) * 1171582230010 + (1 : Int) * 200765594766497630928897388895454729041323348976015963107989431804423926455466490627579449436000715696152597481754016899533119603875620256430728190559067832320) * (200765594766497630928897388895454729041323348976015963107989431804423926455466490627579449436000715696152597481754016899533119603875620256430728190559067832320 : Int) = (12746419314466693701682486184807165155656701925690314479052331691322125165722985319582181801705144941200086488155439172064601025399494462607569759312243327113 : Int) * 200765594766497630928897388895454729041323348976015963107989431804423926455466490627579449436000715696152597481754016899533119603875620256430728190559067832320 * 1171582230010 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G030082P04LogY * q11EdgeS004G030082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G030082P04LogY * q11EdgeS004G030082P04LogP6) / ((1 : Rat) - (q11EdgeS004G030082P04LogY ^ 2))))) + ((q11EdgeS004G030082P04LogUp - q11EdgeS004G030082P04LogDown) / q11EdgeS004G030082P04LogDown)) = N3.frac (12746419314466693701682486184807165155656701925690314479052331691322125165722985319582181801705144941200086488155439172064601025399494462607569759312243327113) (200765594766497630928897388895454729041323348976015963107989431804423926455466490627579449436000715696152597481754016899533119603875620256430728190559067832320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G030082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (200765594766497630928897388895454729041323348976015963107989431804423926455466490627579449436000715696152597481754016899533119603875620256430728190559067832320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (19146499134683383076562632455392334846622786424256893454359954052393334050699853003271050399398871965041408298659707727387725792300760293620179003768832000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((12746419314466693701682486184807165155656701925690314479052331691322125165722985319582181801705144941200086488155439172064601025399494462607569759312243327113 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 200765594766497630928897388895454729041323348976015963107989431804423926455466490627579449436000715696152597481754016899533119603875620256430728190559067832320) * (19146499134683383076562632455392334846622786424256893454359954052393334050699853003271050399398871965041408298659707727387725792300760293620179003768832000000000000000000000 : Int) = (14486935165434364141344433709878953990073371910422021874704598783471231141324915355962177991505832989005041372419352808829640083084303988498148121492246286340710960519225401 : Int) * 200765594766497630928897388895454729041323348976015963107989431804423926455466490627579449436000715696152597481754016899533119603875620256430728190559067832320 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G030082P04LogY * q11EdgeS004G030082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G030082P04LogY * q11EdgeS004G030082P04LogP6) / ((1 : Rat) - (q11EdgeS004G030082P04LogY ^ 2))))) + ((q11EdgeS004G030082P04LogUp - q11EdgeS004G030082P04LogDown) / q11EdgeS004G030082P04LogDown)) + ((q11EdgeS004G030082P04LogK : Rat) * L2.hi)) = N3.frac (14486935165434364141344433709878953990073371910422021874704598783471231141324915355962177991505832989005041372419352808829640083084303988498148121492246286340710960519225401) (19146499134683383076562632455392334846622786424256893454359954052393334050699853003271050399398871965041408298659707727387725792300760293620179003768832000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (19146499134683383076562632455392334846622786424256893454359954052393334050699853003271050399398871965041408298659707727387725792300760293620179003768832000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (831930346804 : Int) * 19146499134683383076562632455392334846622786424256893454359954052393334050699853003271050399398871965041408298659707727387725792300760293620179003768832000000000000000000000 ≤ (14486935165418021710024260832384656975587667333123757441985251707251316113383470088013149101845244400770465483404685537916161556493285899741838387851732426020960105245925319 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14512086253746781424723698161600345532822938421243868967886019528046147439637649476390809332392442078974252312655552636099377895789076739618314669894416013303624285022060544 rfl
  have hInt114 : (14486935165418021710024260832384656975587667333123757441985251707251316113383470088013149101845244400770465483404685537916161556493285899741838387851732426020960105245925319 : Int) * 1099511627776 < ((831930346804 : Int)+1) * 19146499134683383076562632455392334846622786424256893454359954052393334050699853003271050399398871965041408298659707727387725792300760293620179003768832000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4634412880936601651838934293791989313799848003013024486473934524347186611062203526880241067006429886067155986004155091288347896511683554001864333874415986696375714977939455 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G030082P04LogY * q11EdgeS004G030082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G030082P04LogY * q11EdgeS004G030082P04LogP6) / ((1 : Rat) - (q11EdgeS004G030082P04LogY ^ 2))))) + ((q11EdgeS004G030082P04LogK : Rat) * L2.lo))) = N3.frac (831930346804) 1099511627776 := root129_rdn_cert (831930346804 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (19146499134683383076562632455392334846622786424256893454359954052393334050699853003271050399398871965041408298659707727387725792300760293620179003768832000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((831930346806 : Int)-1) * 19146499134683383076562632455392334846622786424256893454359954052393334050699853003271050399398871965041408298659707727387725792300760293620179003768832000000000000000000000 < (14486935165434364141344433709878953990073371910422021874704598783471231141324915355962177991505832989005041372419352808829640083084303988498148121492246286340710960519225401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13334280381724163507641412260202101953668894675921513455991178795955822365587031942283413737041907969451971795106198139224051092998875071912516647384342737617990796156338175 rfl
  have hInt118 : (14486935165434364141344433709878953990073371910422021874704598783471231141324915355962177991505832989005041372419352808829640083084303988498148121492246286340710960519225401 : Int) * 1099511627776 ≤ (831930346806 : Int) * 19146499134683383076562632455392334846622786424256893454359954052393334050699853003271050399398871965041408298659707727387725792300760293620179003768832000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5812218752959219568921220195190232892953891748335379998368775256437511685112821060987636662356963995589436503553509588163674699301885221707662356384489262382009203843661824 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G030082P04LogY * q11EdgeS004G030082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G030082P04LogY * q11EdgeS004G030082P04LogP6) / ((1 : Rat) - (q11EdgeS004G030082P04LogY ^ 2))))) + ((q11EdgeS004G030082P04LogUp - q11EdgeS004G030082P04LogDown) / q11EdgeS004G030082P04LogDown)) + ((q11EdgeS004G030082P04LogK : Rat) * L2.hi))) = N3.frac (831930346806) 1099511627776 := root129_rup_cert (831930346806 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G030082P04LogPositive.lo = N3.frac (207982586701) (274877906944) := rfl
  have hBridge121 : q11EdgeS004G030082P04LogPositive.hi = N3.frac (415965173403) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (831930346804 : Int) * 274877906944 = (207982586701 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G030082P04LogY * q11EdgeS004G030082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G030082P04LogY * q11EdgeS004G030082P04LogP6) / ((1 : Rat) - (q11EdgeS004G030082P04LogY ^ 2))))) + ((q11EdgeS004G030082P04LogK : Rat) * L2.lo))) = q11EdgeS004G030082P04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (831930346806 : Int) * 549755813888 = (415965173403 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G030082P04LogY * q11EdgeS004G030082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G030082P04LogY * q11EdgeS004G030082P04LogP6) / ((1 : Rat) - (q11EdgeS004G030082P04LogY ^ 2))))) + ((q11EdgeS004G030082P04LogUp - q11EdgeS004G030082P04LogDown) / q11EdgeS004G030082P04LogDown)) + ((q11EdgeS004G030082P04LogK : Rat) * L2.hi))) = q11EdgeS004G030082P04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G030082P04LogValue : QI := ⟨((207982586701 : Rat) / 274877906944), ((415965173403 : Rat) / 549755813888)⟩
theorem q11EdgeS004G030082P04LogValue_exact : logI q11EdgeS004G030082P04LogArgument = q11EdgeS004G030082P04LogValue := by
  refine q11LogI082_exact q11EdgeS004G030082P04LogArgument q11EdgeS004G030082P04LogK q11EdgeS004G030082P04LogPositive q11EdgeS004G030082P04LogValue q11EdgeS004G030082P04LogK_exact q11EdgeS004G030082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082P04LogArgument = N3.frac (84743674561100791181693973957509855621810201) (39765307621447192390648531926018780025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (39765307621447192390648531926018780025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39765307621447192390648531926018780024999999 rfl
  have hInt7 : (0 : Int) * 39765307621447192390648531926018780025000000 < (84743674561100791181693973957509855621810201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84743674561100791181693973957509855621810200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G030082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G030082P04LogPositive.lo = N3.frac (207982586701) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G030082P04LogPositive.hi = N3.frac (415965173403) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G030082P04LogValue.lo = N3.frac (207982586701) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G030082P04LogValue.hi = N3.frac (415965173403) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (207982586701 : Int) * 274877906944 = (207982586701 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G030082P04LogPositive.lo = q11EdgeS004G030082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (415965173403 : Int) * 549755813888 = (415965173403 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G030082P04LogPositive.hi = q11EdgeS004G030082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G030082P04AtanMagnitude : Rat := ((7106362238549279099899 : Rat) / 5851776678550000000000)
def q11EdgeS004G030082P04AtanReduced : Rat := ((5851776678550000000000 : Rat) / 7106362238549279099899)
def q11EdgeS004G030082P04AtanRatio : Rat := ((2088019998552162700303 : Rat) / 45980778989847116399596)
def q11EdgeS004G030082P04AtanDown : Rat := ((49929607933 : Rat) / 1099511627776)
def q11EdgeS004G030082P04AtanUp : Rat := ((24964803967 : Rat) / 549755813888)
def q11EdgeS004G030082P04AtanIndex : Nat := 3
theorem q11EdgeS004G030082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G030082P04AtanArgument = q11EdgeS004G030082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G030082P04AtanArgument = N3.frac (7106362238549279099899) (5851776678550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5851776678550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5851776678549999999999 rfl
  have hInt5 : (0 : Int) * 5851776678550000000000 ≤ (7106362238549279099899 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7106362238549279099899 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G030082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G030082P04AtanMagnitude = N3.frac (7106362238549279099899) (5851776678550000000000) := rfl
  have hInt8 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7106362238549279099899 : Int) * 5851776678550000000000 = (7106362238549279099899 : Int) * 5851776678550000000000 := rfl
  have hBridge11 : q11EdgeS004G030082P04AtanArgument = q11EdgeS004G030082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G030082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G030082P04AtanMagnitude = q11EdgeS004G030082P04AtanReduced := by
  have hBridge1 : q11EdgeS004G030082P04AtanMagnitude = N3.frac (7106362238549279099899) (5851776678550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5851776678550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5851776678549999999999 rfl
  have hInt5 : (1 : Int) * 5851776678550000000000 < (7106362238549279099899 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1254585559999279099898 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G030082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7106362238549279099899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7106362238549279099899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5851776678550000000000 * (7106362238549279099899 : Int) = (5851776678550000000000 : Int) * 1 * (7106362238549279099899 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G030082P04AtanMagnitude) = N3.frac (5851776678550000000000) (7106362238549279099899) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G030082P04AtanReduced = N3.frac (5851776678550000000000) (7106362238549279099899) := rfl
  have hInt14 : (7106362238549279099899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7106362238549279099899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5851776678550000000000 : Int) * 7106362238549279099899 = (5851776678550000000000 : Int) * 7106362238549279099899 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G030082P04AtanMagnitude) = q11EdgeS004G030082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G030082P04AtanIndex_exact : atIdx q11EdgeS004G030082P04AtanReduced = q11EdgeS004G030082P04AtanIndex := by
  have hBridge1 : q11EdgeS004G030082P04AtanReduced = N3.frac (5851776678550000000000) (7106362238549279099899) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (7106362238549279099899 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7106362238549279099898 rfl
  have hInt12 : (1 : Int) * 7106362238549279099899 ≤ (5851776678550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39707851189850720900101 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G030082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (7106362238549279099899 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7106362238549279099898 rfl
  have hInt24 : (3 : Int) * 7106362238549279099899 ≤ (5851776678550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25495126712752162700303 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G030082P04AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (7106362238549279099899 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7106362238549279099898 rfl
  have hInt36 : (5 : Int) * 7106362238549279099899 ≤ (5851776678550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11282402235653604500505 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G030082P04AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G030082P04AtanIndex]
theorem q11EdgeS004G030082P04AtanRatio_exact : (q11EdgeS004G030082P04AtanReduced - (q11EdgeS004G030082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G030082P04AtanReduced * ((q11EdgeS004G030082P04AtanIndex : Rat) / 4)) = q11EdgeS004G030082P04AtanRatio := by
  have hBridge1 : q11EdgeS004G030082P04AtanReduced = N3.frac (5851776678550000000000) (7106362238549279099899) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G030082P04AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G030082P04AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G030082P04AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G030082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7106362238549279099899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28425448954197116399596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5851776678550000000000 : Int) * 4 - (3 : Int) * 7106362238549279099899) * (28425448954197116399596 : Int) = (2088019998552162700303 : Int) * 7106362238549279099899 * 4 := rfl
  have hBridge16 : (q11EdgeS004G030082P04AtanReduced - ((q11EdgeS004G030082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (2088019998552162700303) (28425448954197116399596) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7106362238549279099899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7106362238549279099899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5851776678550000000000 : Int) * (3 : Int) * (7106362238549279099899 : Int) = (4388832508912500000000 : Int) * 7106362238549279099899 * 4 := rfl
  have hBridge22 : (q11EdgeS004G030082P04AtanReduced * ((q11EdgeS004G030082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (4388832508912500000000) (7106362238549279099899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7106362238549279099899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7106362238549279099899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 7106362238549279099899 + (4388832508912500000000 : Int) * 1) * (7106362238549279099899 : Int) = (11495194747461779099899 : Int) * 1 * 7106362238549279099899 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G030082P04AtanReduced * ((q11EdgeS004G030082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (11495194747461779099899) (7106362238549279099899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (28425448954197116399596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7106362238549279099899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45980778989847116399596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11495194747461779099899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2088019998552162700303 : Int) * 7106362238549279099899 * (45980778989847116399596 : Int) = (2088019998552162700303 : Int) * 28425448954197116399596 * (11495194747461779099899 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G030082P04AtanReduced - ((q11EdgeS004G030082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G030082P04AtanReduced * ((q11EdgeS004G030082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2088019998552162700303) (45980778989847116399596) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G030082P04AtanRatio = N3.frac (2088019998552162700303) (45980778989847116399596) := rfl
  have hInt35 : (45980778989847116399596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (45980778989847116399596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2088019998552162700303 : Int) * 45980778989847116399596 = (2088019998552162700303 : Int) * 45980778989847116399596 := rfl
  have hBridge38 : ((q11EdgeS004G030082P04AtanReduced - ((q11EdgeS004G030082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G030082P04AtanReduced * ((q11EdgeS004G030082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G030082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G030082P04AtanDown_exact : rdn q11EdgeS004G030082P04AtanRatio = q11EdgeS004G030082P04AtanDown := by
  have hBridge1 : q11EdgeS004G030082P04AtanRatio = N3.frac (2088019998552162700303) (45980778989847116399596) := rfl
  have hInt2 : 0 < (45980778989847116399596 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (49929607933 : Int) * 45980778989847116399596 ≤ (2088019998552162700303 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19939264412900338821060 rfl
  have hInt4 : (2088019998552162700303 : Int) * 1099511627776 < ((49929607933 : Int)+1) * 45980778989847116399596 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26041514576946777578535 rfl
  have hBridge5 : (rdn q11EdgeS004G030082P04AtanRatio) = N3.frac (49929607933) 1099511627776 := root129_rdn_cert (49929607933 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G030082P04AtanDown = N3.frac (49929607933) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49929607933 : Int) * 1099511627776 = (49929607933 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G030082P04AtanRatio) = q11EdgeS004G030082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G030082P04AtanUp_exact : rup q11EdgeS004G030082P04AtanRatio = q11EdgeS004G030082P04AtanUp := by
  have hBridge1 : q11EdgeS004G030082P04AtanRatio = N3.frac (2088019998552162700303) (45980778989847116399596) := rfl
  have hInt2 : 0 < (45980778989847116399596 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((49929607934 : Int)-1) * 45980778989847116399596 < (2088019998552162700303 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19939264412900338821059 rfl
  have hInt4 : (2088019998552162700303 : Int) * 1099511627776 ≤ (49929607934 : Int) * 45980778989847116399596 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26041514576946777578536 rfl
  have hBridge5 : (rup q11EdgeS004G030082P04AtanRatio) = N3.frac (49929607934) 1099511627776 := root129_rup_cert (49929607934 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G030082P04AtanUp = N3.frac (24964803967) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49929607934 : Int) * 549755813888 = (24964803967 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G030082P04AtanRatio) = q11EdgeS004G030082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G030082P04AtanH0 : Rat := ((8941353117422826753547943522656678559783060229190159871437395588764665471532752420603406363168283149942591405490104697953293 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G030082P04AtanH1 : Rat := ((2464017065775632108105108519202402151930787503468272911094975923293881830008699617773601020944445723 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G030082P04AtanH2 : Rat := ((1222624384247881320818534001780801062221767059015373997657779089407719874813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G030082P04AtanH3 : Rat := ((144456990212222211447175644802970844111021574158319 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G030082P04AtanH4 : Rat := ((13275747324025833052975535 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G030082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G030082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G030082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G030082P04AtanP1 : Rat := ((2492965748343096532489 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G030082P04AtanP2 : Rat := ((6214878222411855311623007604149975432535121 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G030082P04AtanP3 : Rat := ((15493478538596184408958931929752461856128677557252845969810046169 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G030082P04AtanP4 : Rat := ((38624711319409142497811331664056242977508352025716640041542893390484264630580898484641 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G030082P04AtanP5 : Rat := ((96290082358926884367172719720044012654163083186293971174271868448814000488841401128544489896346441724001449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G030082P04AtanP6 : Rat := ((240047877225940558134146289403531093835809707561614564587889826003353592035704115970027794069991695402617441044727260317911576561 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G030082P04AtanH6_exact : hsum (-q11EdgeS004G030082P04AtanDown ^ 2) 6 0 = q11EdgeS004G030082P04AtanH6 := by
  have hBridge1 : q11EdgeS004G030082P04AtanDown = N3.frac (49929607933) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49929607933 : Int) * (49929607933 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2492965748343096532489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082P04AtanDown * q11EdgeS004G030082P04AtanDown) = N3.frac (2492965748343096532489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P04AtanDown ^ 2) = (q11EdgeS004G030082P04AtanDown * q11EdgeS004G030082P04AtanDown) := pow_two q11EdgeS004G030082P04AtanDown
  have hBridge8 : (q11EdgeS004G030082P04AtanDown ^ 2) = N3.frac (2492965748343096532489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P04AtanDown ^ 2)) = N3.frac (-2492965748343096532489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2492965748343096532489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G030082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G030082P04AtanH5_exact : hsum (-q11EdgeS004G030082P04AtanDown ^ 2) 5 1 = q11EdgeS004G030082P04AtanH5 := by
  have hBridge1 : q11EdgeS004G030082P04AtanDown = N3.frac (49929607933) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49929607933 : Int) * (49929607933 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2492965748343096532489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082P04AtanDown * q11EdgeS004G030082P04AtanDown) = N3.frac (2492965748343096532489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P04AtanDown ^ 2) = (q11EdgeS004G030082P04AtanDown * q11EdgeS004G030082P04AtanDown) := pow_two q11EdgeS004G030082P04AtanDown
  have hBridge8 : (q11EdgeS004G030082P04AtanDown ^ 2) = N3.frac (2492965748343096532489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P04AtanDown ^ 2)) = N3.frac (-2492965748343096532489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2492965748343096532489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2492965748343096532489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G030082P04AtanDown ^ 2)) * q11EdgeS004G030082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G030082P04AtanDown ^ 2)) * q11EdgeS004G030082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G030082P04AtanDown ^ 2)) * q11EdgeS004G030082P04AtanH6)) = q11EdgeS004G030082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082P04AtanDown ^ 2) 5 0 q11EdgeS004G030082P04AtanH6 q11EdgeS004G030082P04AtanH5 q11EdgeS004G030082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1f5d9725e82193c2 : q11EdgeS004G030082P04AtanH4 = N3.frac (13275747324025833052975535) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G030082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P04AtanH4_exact : hsum (-q11EdgeS004G030082P04AtanDown ^ 2) 4 2 = q11EdgeS004G030082P04AtanH4 := by
  have hBridge1 : q11EdgeS004G030082P04AtanDown = N3.frac (49929607933) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49929607933 : Int) * (49929607933 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2492965748343096532489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082P04AtanDown * q11EdgeS004G030082P04AtanDown) = N3.frac (2492965748343096532489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P04AtanDown ^ 2) = (q11EdgeS004G030082P04AtanDown * q11EdgeS004G030082P04AtanDown) := pow_two q11EdgeS004G030082P04AtanDown
  have hBridge8 : (q11EdgeS004G030082P04AtanDown ^ 2) = N3.frac (2492965748343096532489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P04AtanDown ^ 2)) = N3.frac (-2492965748343096532489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2492965748343096532489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P04AtanH4 = N3.frac (13275747324025833052975535) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1f5d9725e82193c2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2492965748343096532489 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2492965748343096532489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G030082P04AtanDown ^ 2)) * q11EdgeS004G030082P04AtanH5) = N3.frac (-2492965748343096532489) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2492965748343096532489 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13275747324025833052975535 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G030082P04AtanDown ^ 2)) * q11EdgeS004G030082P04AtanH5)) = N3.frac (13275747324025833052975535) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13275747324025833052975535 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13275747324025833052975535 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G030082P04AtanDown ^ 2)) * q11EdgeS004G030082P04AtanH5)) = q11EdgeS004G030082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082P04AtanDown ^ 2) 4 1 q11EdgeS004G030082P04AtanH5 q11EdgeS004G030082P04AtanH4 q11EdgeS004G030082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0432a8b1e20f91a5 : q11EdgeS004G030082P04AtanH3 = N3.frac (144456990212222211447175644802970844111021574158319) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G030082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P04AtanH3_exact : hsum (-q11EdgeS004G030082P04AtanDown ^ 2) 3 3 = q11EdgeS004G030082P04AtanH3 := by
  have hBridge1 : q11EdgeS004G030082P04AtanDown = N3.frac (49929607933) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49929607933 : Int) * (49929607933 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2492965748343096532489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082P04AtanDown * q11EdgeS004G030082P04AtanDown) = N3.frac (2492965748343096532489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P04AtanDown ^ 2) = (q11EdgeS004G030082P04AtanDown * q11EdgeS004G030082P04AtanDown) := pow_two q11EdgeS004G030082P04AtanDown
  have hBridge8 : (q11EdgeS004G030082P04AtanDown ^ 2) = N3.frac (2492965748343096532489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P04AtanDown ^ 2)) = N3.frac (-2492965748343096532489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2492965748343096532489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P04AtanH3 = N3.frac (144456990212222211447175644802970844111021574158319) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0432a8b1e20f91a5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082P04AtanH4 = N3.frac (13275747324025833052975535) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1f5d9725e82193c2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2492965748343096532489 : Int) * (13275747324025833052975535 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-33095983362453922141307662277310690702249656615 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082P04AtanDown ^ 2)) * q11EdgeS004G030082P04AtanH4) = N3.frac (-33095983362453922141307662277310690702249656615) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-33095983362453922141307662277310690702249656615 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144456990212222211447175644802970844111021574158319 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G030082P04AtanDown ^ 2)) * q11EdgeS004G030082P04AtanH4)) = N3.frac (144456990212222211447175644802970844111021574158319) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144456990212222211447175644802970844111021574158319 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144456990212222211447175644802970844111021574158319 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G030082P04AtanDown ^ 2)) * q11EdgeS004G030082P04AtanH4)) = q11EdgeS004G030082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082P04AtanDown ^ 2) 3 2 q11EdgeS004G030082P04AtanH4 q11EdgeS004G030082P04AtanH3 q11EdgeS004G030082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f5eb19478dfdeaa4 : q11EdgeS004G030082P04AtanH2 = N3.frac (1222624384247881320818534001780801062221767059015373997657779089407719874813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G030082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P04AtanH2_exact : hsum (-q11EdgeS004G030082P04AtanDown ^ 2) 2 4 = q11EdgeS004G030082P04AtanH2 := by
  have hBridge1 : q11EdgeS004G030082P04AtanDown = N3.frac (49929607933) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49929607933 : Int) * (49929607933 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2492965748343096532489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082P04AtanDown * q11EdgeS004G030082P04AtanDown) = N3.frac (2492965748343096532489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P04AtanDown ^ 2) = (q11EdgeS004G030082P04AtanDown * q11EdgeS004G030082P04AtanDown) := pow_two q11EdgeS004G030082P04AtanDown
  have hBridge8 : (q11EdgeS004G030082P04AtanDown ^ 2) = N3.frac (2492965748343096532489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P04AtanDown ^ 2)) = N3.frac (-2492965748343096532489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2492965748343096532489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P04AtanH2 = N3.frac (1222624384247881320818534001780801062221767059015373997657779089407719874813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f5eb19478dfdeaa4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082P04AtanH3 = N3.frac (144456990212222211447175644802970844111021574158319) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0432a8b1e20f91a5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2492965748343096532489 : Int) * (144456990212222211447175644802970844111021574158319 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-360126328707803916538233246808293849335856303885988064098801617613125991 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082P04AtanDown ^ 2)) * q11EdgeS004G030082P04AtanH3) = N3.frac (-360126328707803916538233246808293849335856303885988064098801617613125991) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-360126328707803916538233246808293849335856303885988064098801617613125991 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222624384247881320818534001780801062221767059015373997657779089407719874813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G030082P04AtanDown ^ 2)) * q11EdgeS004G030082P04AtanH3)) = N3.frac (1222624384247881320818534001780801062221767059015373997657779089407719874813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222624384247881320818534001780801062221767059015373997657779089407719874813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222624384247881320818534001780801062221767059015373997657779089407719874813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G030082P04AtanDown ^ 2)) * q11EdgeS004G030082P04AtanH3)) = q11EdgeS004G030082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082P04AtanDown ^ 2) 2 3 q11EdgeS004G030082P04AtanH3 q11EdgeS004G030082P04AtanH2 q11EdgeS004G030082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_907abb1df2d7bce7 : q11EdgeS004G030082P04AtanH1 = N3.frac (2464017065775632108105108519202402151930787503468272911094975923293881830008699617773601020944445723) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G030082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P04AtanH1_exact : hsum (-q11EdgeS004G030082P04AtanDown ^ 2) 1 5 = q11EdgeS004G030082P04AtanH1 := by
  have hBridge1 : q11EdgeS004G030082P04AtanDown = N3.frac (49929607933) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49929607933 : Int) * (49929607933 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2492965748343096532489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082P04AtanDown * q11EdgeS004G030082P04AtanDown) = N3.frac (2492965748343096532489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P04AtanDown ^ 2) = (q11EdgeS004G030082P04AtanDown * q11EdgeS004G030082P04AtanDown) := pow_two q11EdgeS004G030082P04AtanDown
  have hBridge8 : (q11EdgeS004G030082P04AtanDown ^ 2) = N3.frac (2492965748343096532489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P04AtanDown ^ 2)) = N3.frac (-2492965748343096532489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2492965748343096532489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P04AtanH1 = N3.frac (2464017065775632108105108519202402151930787503468272911094975923293881830008699617773601020944445723) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_907abb1df2d7bce7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082P04AtanH2 = N3.frac (1222624384247881320818534001780801062221767059015373997657779089407719874813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f5eb19478dfdeaa4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2492965748343096532489 : Int) * (1222624384247881320818534001780801062221767059015373997657779089407719874813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-3047960713019037061141551423430540435336219853661038193857133740781953267940217502920189467299557 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082P04AtanDown ^ 2)) * q11EdgeS004G030082P04AtanH2) = N3.frac (-3047960713019037061141551423430540435336219853661038193857133740781953267940217502920189467299557) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-3047960713019037061141551423430540435336219853661038193857133740781953267940217502920189467299557 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464017065775632108105108519202402151930787503468272911094975923293881830008699617773601020944445723 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G030082P04AtanDown ^ 2)) * q11EdgeS004G030082P04AtanH2)) = N3.frac (2464017065775632108105108519202402151930787503468272911094975923293881830008699617773601020944445723) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464017065775632108105108519202402151930787503468272911094975923293881830008699617773601020944445723 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464017065775632108105108519202402151930787503468272911094975923293881830008699617773601020944445723 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G030082P04AtanDown ^ 2)) * q11EdgeS004G030082P04AtanH2)) = q11EdgeS004G030082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082P04AtanDown ^ 2) 1 4 q11EdgeS004G030082P04AtanH2 q11EdgeS004G030082P04AtanH1 q11EdgeS004G030082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_95fc008cca380a3b : q11EdgeS004G030082P04AtanH0 = N3.frac (8941353117422826753547943522656678559783060229190159871437395588764665471532752420603406363168283149942591405490104697953293) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G030082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P04AtanH0_exact : hsum (-q11EdgeS004G030082P04AtanDown ^ 2) 0 6 = q11EdgeS004G030082P04AtanH0 := by
  have hBridge1 : q11EdgeS004G030082P04AtanDown = N3.frac (49929607933) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49929607933 : Int) * (49929607933 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2492965748343096532489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082P04AtanDown * q11EdgeS004G030082P04AtanDown) = N3.frac (2492965748343096532489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P04AtanDown ^ 2) = (q11EdgeS004G030082P04AtanDown * q11EdgeS004G030082P04AtanDown) := pow_two q11EdgeS004G030082P04AtanDown
  have hBridge8 : (q11EdgeS004G030082P04AtanDown ^ 2) = N3.frac (2492965748343096532489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P04AtanDown ^ 2)) = N3.frac (-2492965748343096532489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2492965748343096532489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P04AtanH0 = N3.frac (8941353117422826753547943522656678559783060229190159871437395588764665471532752420603406363168283149942591405490104697953293) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_95fc008cca380a3b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082P04AtanH1 = N3.frac (2464017065775632108105108519202402151930787503468272911094975923293881830008699617773601020944445723) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_907abb1df2d7bce7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2492965748343096532489 : Int) * (2464017065775632108105108519202402151930787503468272911094975923293881830008699617773601020944445723 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-6142710148311509609816408333757584769370342963099600520839081648678538755602318788314785947394435982813085395465366594547 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082P04AtanDown ^ 2)) * q11EdgeS004G030082P04AtanH1) = N3.frac (-6142710148311509609816408333757584769370342963099600520839081648678538755602318788314785947394435982813085395465366594547) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-6142710148311509609816408333757584769370342963099600520839081648678538755602318788314785947394435982813085395465366594547 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8941353117422826753547943522656678559783060229190159871437395588764665471532752420603406363168283149942591405490104697953293 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G030082P04AtanDown ^ 2)) * q11EdgeS004G030082P04AtanH1)) = N3.frac (8941353117422826753547943522656678559783060229190159871437395588764665471532752420603406363168283149942591405490104697953293) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8941353117422826753547943522656678559783060229190159871437395588764665471532752420603406363168283149942591405490104697953293 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8941353117422826753547943522656678559783060229190159871437395588764665471532752420603406363168283149942591405490104697953293 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G030082P04AtanDown ^ 2)) * q11EdgeS004G030082P04AtanH1)) = q11EdgeS004G030082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082P04AtanDown ^ 2) 0 5 q11EdgeS004G030082P04AtanH1 q11EdgeS004G030082P04AtanH0 q11EdgeS004G030082P04AtanH1_exact hBridge33
theorem q11EdgeS004G030082P04AtanP0_exact : (q11EdgeS004G030082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G030082P04AtanP0 := by
  have hBridge1 : q11EdgeS004G030082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G030082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3a34aa5a41581695 : q11EdgeS004G030082P04AtanP1 = N3.frac (2492965748343096532489) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G030082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P04AtanP1_exact : (q11EdgeS004G030082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G030082P04AtanP1 := by
  have hBridge1 : q11EdgeS004G030082P04AtanP1 = N3.frac (2492965748343096532489) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3a34aa5a41581695
  have hBridge2 : q11EdgeS004G030082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G030082P04AtanDown = N3.frac (49929607933) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49929607933 : Int) * (49929607933 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2492965748343096532489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G030082P04AtanDown * q11EdgeS004G030082P04AtanDown) = N3.frac (2492965748343096532489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P04AtanDown ^ 2) = (q11EdgeS004G030082P04AtanDown * q11EdgeS004G030082P04AtanDown) := pow_two q11EdgeS004G030082P04AtanDown
  have hBridge10 : (q11EdgeS004G030082P04AtanDown ^ 2) = N3.frac (2492965748343096532489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2492965748343096532489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2492965748343096532489 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P04AtanP0 * (q11EdgeS004G030082P04AtanDown ^ 2)) = N3.frac (2492965748343096532489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2492965748343096532489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2492965748343096532489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082P04AtanP0 * (q11EdgeS004G030082P04AtanDown ^ 2)) = q11EdgeS004G030082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P04AtanDown ^ 2) 0 q11EdgeS004G030082P04AtanP0 q11EdgeS004G030082P04AtanP1 q11EdgeS004G030082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a80776daf8f6c0de : q11EdgeS004G030082P04AtanP2 = N3.frac (6214878222411855311623007604149975432535121) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G030082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P04AtanP2_exact : (q11EdgeS004G030082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G030082P04AtanP2 := by
  have hBridge1 : q11EdgeS004G030082P04AtanP2 = N3.frac (6214878222411855311623007604149975432535121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a80776daf8f6c0de
  have hBridge2 : q11EdgeS004G030082P04AtanP1 = N3.frac (2492965748343096532489) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3a34aa5a41581695
  have hBridge3 : q11EdgeS004G030082P04AtanDown = N3.frac (49929607933) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49929607933 : Int) * (49929607933 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2492965748343096532489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G030082P04AtanDown * q11EdgeS004G030082P04AtanDown) = N3.frac (2492965748343096532489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P04AtanDown ^ 2) = (q11EdgeS004G030082P04AtanDown * q11EdgeS004G030082P04AtanDown) := pow_two q11EdgeS004G030082P04AtanDown
  have hBridge10 : (q11EdgeS004G030082P04AtanDown ^ 2) = N3.frac (2492965748343096532489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2492965748343096532489 : Int) * (2492965748343096532489 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (6214878222411855311623007604149975432535121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P04AtanP1 * (q11EdgeS004G030082P04AtanDown ^ 2)) = N3.frac (6214878222411855311623007604149975432535121) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6214878222411855311623007604149975432535121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (6214878222411855311623007604149975432535121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082P04AtanP1 * (q11EdgeS004G030082P04AtanDown ^ 2)) = q11EdgeS004G030082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P04AtanDown ^ 2) 1 q11EdgeS004G030082P04AtanP1 q11EdgeS004G030082P04AtanP2 q11EdgeS004G030082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e6c9362150198ca7 : q11EdgeS004G030082P04AtanP3 = N3.frac (15493478538596184408958931929752461856128677557252845969810046169) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G030082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P04AtanP3_exact : (q11EdgeS004G030082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G030082P04AtanP3 := by
  have hBridge1 : q11EdgeS004G030082P04AtanP3 = N3.frac (15493478538596184408958931929752461856128677557252845969810046169) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e6c9362150198ca7
  have hBridge2 : q11EdgeS004G030082P04AtanP2 = N3.frac (6214878222411855311623007604149975432535121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a80776daf8f6c0de
  have hBridge3 : q11EdgeS004G030082P04AtanDown = N3.frac (49929607933) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49929607933 : Int) * (49929607933 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2492965748343096532489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G030082P04AtanDown * q11EdgeS004G030082P04AtanDown) = N3.frac (2492965748343096532489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P04AtanDown ^ 2) = (q11EdgeS004G030082P04AtanDown * q11EdgeS004G030082P04AtanDown) := pow_two q11EdgeS004G030082P04AtanDown
  have hBridge10 : (q11EdgeS004G030082P04AtanDown ^ 2) = N3.frac (2492965748343096532489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6214878222411855311623007604149975432535121 : Int) * (2492965748343096532489 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (15493478538596184408958931929752461856128677557252845969810046169 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P04AtanP2 * (q11EdgeS004G030082P04AtanDown ^ 2)) = N3.frac (15493478538596184408958931929752461856128677557252845969810046169) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15493478538596184408958931929752461856128677557252845969810046169 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (15493478538596184408958931929752461856128677557252845969810046169 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082P04AtanP2 * (q11EdgeS004G030082P04AtanDown ^ 2)) = q11EdgeS004G030082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P04AtanDown ^ 2) 2 q11EdgeS004G030082P04AtanP2 q11EdgeS004G030082P04AtanP3 q11EdgeS004G030082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5b4d5a6bb59de56d : q11EdgeS004G030082P04AtanP4 = N3.frac (38624711319409142497811331664056242977508352025716640041542893390484264630580898484641) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G030082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P04AtanP4_exact : (q11EdgeS004G030082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G030082P04AtanP4 := by
  have hBridge1 : q11EdgeS004G030082P04AtanP4 = N3.frac (38624711319409142497811331664056242977508352025716640041542893390484264630580898484641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5b4d5a6bb59de56d
  have hBridge2 : q11EdgeS004G030082P04AtanP3 = N3.frac (15493478538596184408958931929752461856128677557252845969810046169) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e6c9362150198ca7
  have hBridge3 : q11EdgeS004G030082P04AtanDown = N3.frac (49929607933) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49929607933 : Int) * (49929607933 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2492965748343096532489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G030082P04AtanDown * q11EdgeS004G030082P04AtanDown) = N3.frac (2492965748343096532489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P04AtanDown ^ 2) = (q11EdgeS004G030082P04AtanDown * q11EdgeS004G030082P04AtanDown) := pow_two q11EdgeS004G030082P04AtanDown
  have hBridge10 : (q11EdgeS004G030082P04AtanDown ^ 2) = N3.frac (2492965748343096532489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15493478538596184408958931929752461856128677557252845969810046169 : Int) * (2492965748343096532489 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (38624711319409142497811331664056242977508352025716640041542893390484264630580898484641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P04AtanP3 * (q11EdgeS004G030082P04AtanDown ^ 2)) = N3.frac (38624711319409142497811331664056242977508352025716640041542893390484264630580898484641) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38624711319409142497811331664056242977508352025716640041542893390484264630580898484641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (38624711319409142497811331664056242977508352025716640041542893390484264630580898484641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082P04AtanP3 * (q11EdgeS004G030082P04AtanDown ^ 2)) = q11EdgeS004G030082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P04AtanDown ^ 2) 3 q11EdgeS004G030082P04AtanP3 q11EdgeS004G030082P04AtanP4 q11EdgeS004G030082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c13e26bb7ffdd4a9 : q11EdgeS004G030082P04AtanP5 = N3.frac (96290082358926884367172719720044012654163083186293971174271868448814000488841401128544489896346441724001449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G030082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P04AtanP5_exact : (q11EdgeS004G030082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G030082P04AtanP5 := by
  have hBridge1 : q11EdgeS004G030082P04AtanP5 = N3.frac (96290082358926884367172719720044012654163083186293971174271868448814000488841401128544489896346441724001449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c13e26bb7ffdd4a9
  have hBridge2 : q11EdgeS004G030082P04AtanP4 = N3.frac (38624711319409142497811331664056242977508352025716640041542893390484264630580898484641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5b4d5a6bb59de56d
  have hBridge3 : q11EdgeS004G030082P04AtanDown = N3.frac (49929607933) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49929607933 : Int) * (49929607933 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2492965748343096532489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G030082P04AtanDown * q11EdgeS004G030082P04AtanDown) = N3.frac (2492965748343096532489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P04AtanDown ^ 2) = (q11EdgeS004G030082P04AtanDown * q11EdgeS004G030082P04AtanDown) := pow_two q11EdgeS004G030082P04AtanDown
  have hBridge10 : (q11EdgeS004G030082P04AtanDown ^ 2) = N3.frac (2492965748343096532489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38624711319409142497811331664056242977508352025716640041542893390484264630580898484641 : Int) * (2492965748343096532489 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (96290082358926884367172719720044012654163083186293971174271868448814000488841401128544489896346441724001449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P04AtanP4 * (q11EdgeS004G030082P04AtanDown ^ 2)) = N3.frac (96290082358926884367172719720044012654163083186293971174271868448814000488841401128544489896346441724001449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (96290082358926884367172719720044012654163083186293971174271868448814000488841401128544489896346441724001449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (96290082358926884367172719720044012654163083186293971174271868448814000488841401128544489896346441724001449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082P04AtanP4 * (q11EdgeS004G030082P04AtanDown ^ 2)) = q11EdgeS004G030082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P04AtanDown ^ 2) 4 q11EdgeS004G030082P04AtanP4 q11EdgeS004G030082P04AtanP5 q11EdgeS004G030082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0d6658f461188f84 : q11EdgeS004G030082P04AtanP6 = N3.frac (240047877225940558134146289403531093835809707561614564587889826003353592035704115970027794069991695402617441044727260317911576561) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G030082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P04AtanP6_exact : (q11EdgeS004G030082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G030082P04AtanP6 := by
  have hBridge1 : q11EdgeS004G030082P04AtanP6 = N3.frac (240047877225940558134146289403531093835809707561614564587889826003353592035704115970027794069991695402617441044727260317911576561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0d6658f461188f84
  have hBridge2 : q11EdgeS004G030082P04AtanP5 = N3.frac (96290082358926884367172719720044012654163083186293971174271868448814000488841401128544489896346441724001449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c13e26bb7ffdd4a9
  have hBridge3 : q11EdgeS004G030082P04AtanDown = N3.frac (49929607933) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49929607933 : Int) * (49929607933 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2492965748343096532489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G030082P04AtanDown * q11EdgeS004G030082P04AtanDown) = N3.frac (2492965748343096532489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P04AtanDown ^ 2) = (q11EdgeS004G030082P04AtanDown * q11EdgeS004G030082P04AtanDown) := pow_two q11EdgeS004G030082P04AtanDown
  have hBridge10 : (q11EdgeS004G030082P04AtanDown ^ 2) = N3.frac (2492965748343096532489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (96290082358926884367172719720044012654163083186293971174271868448814000488841401128544489896346441724001449 : Int) * (2492965748343096532489 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (240047877225940558134146289403531093835809707561614564587889826003353592035704115970027794069991695402617441044727260317911576561 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P04AtanP5 * (q11EdgeS004G030082P04AtanDown ^ 2)) = N3.frac (240047877225940558134146289403531093835809707561614564587889826003353592035704115970027794069991695402617441044727260317911576561) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (240047877225940558134146289403531093835809707561614564587889826003353592035704115970027794069991695402617441044727260317911576561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (240047877225940558134146289403531093835809707561614564587889826003353592035704115970027794069991695402617441044727260317911576561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082P04AtanP5 * (q11EdgeS004G030082P04AtanDown ^ 2)) = q11EdgeS004G030082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P04AtanDown ^ 2) 5 q11EdgeS004G030082P04AtanP5 q11EdgeS004G030082P04AtanP6 q11EdgeS004G030082P04AtanP5_exact hBridge19
def q11EdgeS004G030082P04AtanSeries : QI := ⟨((7016239541872147978880608529449443153231870777966495433109820763897723562034880650792188191567005595958031108256514794979305937491581435960697101722683533749227 : Rat) / (45045 * 2 ^ 520)), ((7016239542012767225389082417140140053319653423833406427552683984225502794108609514546264564949194070857038641698314843380896273342156880437709551049117611529237 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G030082P04AtanShifted : QI := ⟨((10157536867695475512396436276542868113012255444665201075212962182061448374954549045359967884342870172500900325305485435291565014740929873483289513569269945415909071935449700859 : Rat) / (4295825958251953125 * 2 ^ 520)), ((10157536867708886008789934343730271654328618064696006822548283043579855894119284426201564751878486301740262840082535230310339666461347856738881242666746684907398358220104951301 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G030082P04AtanPositive : QI := ⟨((13003836110751610921183034284135126802600814749235919735339499283092761260065417226407041195821401049746413985915317864099889548998384238668222529311868259236086561512041060859 : Rat) / (4295825958251953125 * 2 ^ 520)), ((13003836110765021417650257291288871199184549434213525084580619465093173705951290037086583236786541461648134951346777835498095046062065193623119354069899702492619439559328032261 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G030082P04AtanValue : QI := ⟨((484838272367 : Rat) / 549755813888), ((30302392023 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_f721800d54ab0b96 : q11EdgeS004G030082P04AtanSeries.lo = N3.frac (7016239541872147978880608529449443153231870777966495433109820763897723562034880650792188191567005595958031108256514794979305937491581435960697101722683533749227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G030082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bb88a4c4a30cda93 : q11EdgeS004G030082P04AtanSeries.hi = N3.frac (7016239542012767225389082417140140053319653423833406427552683984225502794108609514546264564949194070857038641698314843380896273342156880437709551049117611529237) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G030082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P04AtanSeries_exact : atser q11EdgeS004G030082P04AtanRatio = q11EdgeS004G030082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G030082P04AtanRatio q11EdgeS004G030082P04AtanDown q11EdgeS004G030082P04AtanUp q11EdgeS004G030082P04AtanH0 q11EdgeS004G030082P04AtanP6 q11EdgeS004G030082P04AtanSeries
    q11EdgeS004G030082P04AtanDown_exact q11EdgeS004G030082P04AtanUp_exact q11EdgeS004G030082P04AtanH0_exact q11EdgeS004G030082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082P04AtanDown = N3.frac (49929607933) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G030082P04AtanUp = N3.frac (24964803967) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G030082P04AtanH0 = N3.frac (8941353117422826753547943522656678559783060229190159871437395588764665471532752420603406363168283149942591405490104697953293) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_95fc008cca380a3b
  have hBridge7 : q11EdgeS004G030082P04AtanP6 = N3.frac (240047877225940558134146289403531093835809707561614564587889826003353592035704115970027794069991695402617441044727260317911576561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0d6658f461188f84
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (49929607933 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49929607933 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G030082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (49929607933 : Int) * (8941353117422826753547943522656678559783060229190159871437395588764665471532752420603406363168283149942591405490104697953293 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (446438255543429051189232036804674863053975298778389804482458846901643446797532900929084790997269789377363840334136351279929307036273369 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G030082P04AtanDown * q11EdgeS004G030082P04AtanH0) = N3.frac (446438255543429051189232036804674863053975298778389804482458846901643446797532900929084790997269789377363840334136351279929307036273369) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (49929607933 : Int) * (240047877225940558134146289403531093835809707561614564587889826003353592035704115970027794069991695402617441044727260317911576561 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (11985496395040131724801118249585059940996611774146800650335844732147033193509937847977851737027547712018647413350974024590553955052642458413 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G030082P04AtanDown * q11EdgeS004G030082P04AtanP6) = N3.frac (11985496395040131724801118249585059940996611774146800650335844732147033193509937847977851737027547712018647413350974024590553955052642458413) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11985496395040131724801118249585059940996611774146800650335844732147033193509937847977851737027547712018647413350974024590553955052642458413 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (11985496395040131724801118249585059940996611774146800650335844732147033193509937847977851737027547712018647413350974024590553955052642458413 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G030082P04AtanDown * q11EdgeS004G030082P04AtanP6) / (13 : Rat)) = N3.frac (11985496395040131724801118249585059940996611774146800650335844732147033193509937847977851737027547712018647413350974024590553955052642458413) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((446438255543429051189232036804674863053975298778389804482458846901643446797532900929084790997269789377363840334136351279929307036273369 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (11985496395040131724801118249585059940996611774146800650335844732147033193509937847977851737027547712018647413350974024590553955052642458413 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7016239541872147978880608529449443153231870777966495433109820763897723562034880650792188191567005595958031108256514794979305937491581435960697101722683533749227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G030082P04AtanDown * q11EdgeS004G030082P04AtanH0) - ((q11EdgeS004G030082P04AtanDown * q11EdgeS004G030082P04AtanP6) / (13 : Rat))) = N3.frac (7016239541872147978880608529449443153231870777966495433109820763897723562034880650792188191567005595958031108256514794979305937491581435960697101722683533749227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((446438255543429051189232036804674863053975298778389804482458846901643446797532900929084790997269789377363840334136351279929307036273369 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (11985496395040131724801118249585059940996611774146800650335844732147033193509937847977851737027547712018647413350974024590553955052642458413 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7016239541872148061940098547077556006103620247590960824216340358735052068862284644571128222590874882444543645857420439268532512013831426373236010237495770551317 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G030082P04AtanDown * q11EdgeS004G030082P04AtanH0) + ((q11EdgeS004G030082P04AtanDown * q11EdgeS004G030082P04AtanP6) / (13 : Rat))) = N3.frac (7016239541872148061940098547077556006103620247590960824216340358735052068862284644571128222590874882444543645857420439268532512013831426373236010237495770551317) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((24964803967 : Int) * 1099511627776 - (49929607933 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G030082P04AtanUp - q11EdgeS004G030082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((7016239541872148061940098547077556006103620247590960824216340358735052068862284644571128222590874882444543645857420439268532512013831426373236010237495770551317 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7016239542012767225389082417140140053319653423833406427552683984225502794108609514546264564949194070857038641698314843380896273342156880437709551049117611529237 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G030082P04AtanDown * q11EdgeS004G030082P04AtanH0) + ((q11EdgeS004G030082P04AtanDown * q11EdgeS004G030082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G030082P04AtanUp - q11EdgeS004G030082P04AtanDown)) = N3.frac (7016239542012767225389082417140140053319653423833406427552683984225502794108609514546264564949194070857038641698314843380896273342156880437709551049117611529237) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G030082P04AtanSeries.lo = N3.frac (7016239541872147978880608529449443153231870777966495433109820763897723562034880650792188191567005595958031108256514794979305937491581435960697101722683533749227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f721800d54ab0b96
  have hBridge52 : q11EdgeS004G030082P04AtanSeries.hi = N3.frac (7016239542012767225389082417140140053319653423833406427552683984225502794108609514546264564949194070857038641698314843380896273342156880437709551049117611529237) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bb88a4c4a30cda93
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (7016239541872147978880608529449443153231870777966495433109820763897723562034880650792188191567005595958031108256514794979305937491581435960697101722683533749227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7016239541872147978880608529449443153231870777966495433109820763897723562034880650792188191567005595958031108256514794979305937491581435960697101722683533749227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G030082P04AtanDown * q11EdgeS004G030082P04AtanH0) - ((q11EdgeS004G030082P04AtanDown * q11EdgeS004G030082P04AtanP6) / (13 : Rat))) = q11EdgeS004G030082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (7016239542012767225389082417140140053319653423833406427552683984225502794108609514546264564949194070857038641698314843380896273342156880437709551049117611529237 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7016239542012767225389082417140140053319653423833406427552683984225502794108609514546264564949194070857038641698314843380896273342156880437709551049117611529237 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G030082P04AtanDown * q11EdgeS004G030082P04AtanH0) + ((q11EdgeS004G030082P04AtanDown * q11EdgeS004G030082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G030082P04AtanUp - q11EdgeS004G030082P04AtanDown)) = q11EdgeS004G030082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_16eff3a9d89d0755 : q11EdgeS004G030082P04AtanShifted.lo = N3.frac (10157536867695475512396436276542868113012255444665201075212962182061448374954549045359967884342870172500900325305485435291565014740929873483289513569269945415909071935449700859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G030082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_61cec8d1b73b7e6d : q11EdgeS004G030082P04AtanShifted.hi = N3.frac (10157536867708886008789934343730271654328618064696006822548283043579855894119284426201564751878486301740262840082535230310339666461347856738881242666746684907398358220104951301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G030082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P04AtanShifted_exact : atanS q11EdgeS004G030082P04AtanReduced = q11EdgeS004G030082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G030082P04AtanReduced q11EdgeS004G030082P04AtanRatio q11EdgeS004G030082P04AtanIndex q11EdgeS004G030082P04AtanSeries q11EdgeS004G030082P04AtanShifted
    q11EdgeS004G030082P04AtanIndex_exact q11EdgeS004G030082P04AtanRatio_exact q11EdgeS004G030082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G030082P04AtanSeries.lo = N3.frac (7016239541872147978880608529449443153231870777966495433109820763897723562034880650792188191567005595958031108256514794979305937491581435960697101722683533749227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f721800d54ab0b96
  have hBridge9 : q11EdgeS004G030082P04AtanSeries.hi = N3.frac (7016239542012767225389082417140140053319653423833406427552683984225502794108609514546264564949194070857038641698314843380896273342156880437709551049117611529237) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bb88a4c4a30cda93
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (7016239541872147978880608529449443153231870777966495433109820763897723562034880650792188191567005595958031108256514794979305937491581435960697101722683533749227 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (10157536867695475512396436276542868113012255444665201075212962182061448374954549045359967884342870172500900325305485435291565014740929873483289513569269945415909071935449700859 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G030082P04AtanSeries.lo) = N3.frac (10157536867695475512396436276542868113012255444665201075212962182061448374954549045359967884342870172500900325305485435291565014740929873483289513569269945415909071935449700859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (7016239542012767225389082417140140053319653423833406427552683984225502794108609514546264564949194070857038641698314843380896273342156880437709551049117611529237 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (10157536867708886008789934343730271654328618064696006822548283043579855894119284426201564751878486301740262840082535230310339666461347856738881242666746684907398358220104951301 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G030082P04AtanSeries.hi) = N3.frac (10157536867708886008789934343730271654328618064696006822548283043579855894119284426201564751878486301740262840082535230310339666461347856738881242666746684907398358220104951301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G030082P04AtanShifted.lo = N3.frac (10157536867695475512396436276542868113012255444665201075212962182061448374954549045359967884342870172500900325305485435291565014740929873483289513569269945415909071935449700859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_16eff3a9d89d0755
  have hBridge21 : q11EdgeS004G030082P04AtanShifted.hi = N3.frac (10157536867708886008789934343730271654328618064696006822548283043579855894119284426201564751878486301740262840082535230310339666461347856738881242666746684907398358220104951301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_61cec8d1b73b7e6d
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (10157536867695475512396436276542868113012255444665201075212962182061448374954549045359967884342870172500900325305485435291565014740929873483289513569269945415909071935449700859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10157536867695475512396436276542868113012255444665201075212962182061448374954549045359967884342870172500900325305485435291565014740929873483289513569269945415909071935449700859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G030082P04AtanSeries.lo) = q11EdgeS004G030082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (10157536867708886008789934343730271654328618064696006822548283043579855894119284426201564751878486301740262840082535230310339666461347856738881242666746684907398358220104951301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10157536867708886008789934343730271654328618064696006822548283043579855894119284426201564751878486301740262840082535230310339666461347856738881242666746684907398358220104951301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G030082P04AtanSeries.hi) = q11EdgeS004G030082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G030082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6300cd32907e3d5c : q11EdgeS004G030082P04AtanPositive.lo = N3.frac (13003836110751610921183034284135126802600814749235919735339499283092761260065417226407041195821401049746413985915317864099889548998384238668222529311868259236086561512041060859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G030082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_df4901d7b2ab1801 : q11EdgeS004G030082P04AtanPositive.hi = N3.frac (13003836110765021417650257291288871199184549434213525084580619465093173705951290037086583236786541461648134951346777835498095046062065193623119354069899702492619439559328032261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G030082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P04AtanPositive_exact : atanP q11EdgeS004G030082P04AtanMagnitude = q11EdgeS004G030082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G030082P04AtanMagnitude q11EdgeS004G030082P04AtanReduced q11EdgeS004G030082P04AtanShifted q11EdgeS004G030082P04AtanPositive
    q11EdgeS004G030082P04AtanReduced_exact q11EdgeS004G030082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082P04AtanMagnitude = N3.frac (7106362238549279099899) (5851776678550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5851776678550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5851776678549999999999 rfl
  have hInt7 : (1 : Int) * 5851776678550000000000 < (7106362238549279099899 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1254585559999279099898 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G030082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G030082P04AtanShifted.lo = N3.frac (10157536867695475512396436276542868113012255444665201075212962182061448374954549045359967884342870172500900325305485435291565014740929873483289513569269945415909071935449700859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_16eff3a9d89d0755
  have hBridge24 : q11EdgeS004G030082P04AtanShifted.hi = N3.frac (10157536867708886008789934343730271654328618064696006822548283043579855894119284426201564751878486301740262840082535230310339666461347856738881242666746684907398358220104951301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_61cec8d1b73b7e6d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (10157536867708886008789934343730271654328618064696006822548283043579855894119284426201564751878486301740262840082535230310339666461347856738881242666746684907398358220104951301 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (13003836110751610921183034284135126802600814749235919735339499283092761260065417226407041195821401049746413985915317864099889548998384238668222529311868259236086561512041060859 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G030082P04AtanShifted.hi) = N3.frac (13003836110751610921183034284135126802600814749235919735339499283092761260065417226407041195821401049746413985915317864099889548998384238668222529311868259236086561512041060859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (10157536867695475512396436276542868113012255444665201075212962182061448374954549045359967884342870172500900325305485435291565014740929873483289513569269945415909071935449700859 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (13003836110765021417650257291288871199184549434213525084580619465093173705951290037086583236786541461648134951346777835498095046062065193623119354069899702492619439559328032261 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G030082P04AtanShifted.lo) = N3.frac (13003836110765021417650257291288871199184549434213525084580619465093173705951290037086583236786541461648134951346777835498095046062065193623119354069899702492619439559328032261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G030082P04AtanPositive.lo = N3.frac (13003836110751610921183034284135126802600814749235919735339499283092761260065417226407041195821401049746413985915317864099889548998384238668222529311868259236086561512041060859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6300cd32907e3d5c
  have hBridge46 : q11EdgeS004G030082P04AtanPositive.hi = N3.frac (13003836110765021417650257291288871199184549434213525084580619465093173705951290037086583236786541461648134951346777835498095046062065193623119354069899702492619439559328032261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_df4901d7b2ab1801
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (13003836110751610921183034284135126802600814749235919735339499283092761260065417226407041195821401049746413985915317864099889548998384238668222529311868259236086561512041060859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (13003836110751610921183034284135126802600814749235919735339499283092761260065417226407041195821401049746413985915317864099889548998384238668222529311868259236086561512041060859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G030082P04AtanShifted.hi) = q11EdgeS004G030082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (13003836110765021417650257291288871199184549434213525084580619465093173705951290037086583236786541461648134951346777835498095046062065193623119354069899702492619439559328032261 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (13003836110765021417650257291288871199184549434213525084580619465093173705951290037086583236786541461648134951346777835498095046062065193623119354069899702492619439559328032261 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G030082P04AtanShifted.lo) = q11EdgeS004G030082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G030082P04AtanValue_exact : atanI q11EdgeS004G030082P04AtanArgument = q11EdgeS004G030082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G030082P04AtanArgument q11EdgeS004G030082P04AtanMagnitude q11EdgeS004G030082P04AtanPositive q11EdgeS004G030082P04AtanValue
    q11EdgeS004G030082P04AtanMagnitude_exact q11EdgeS004G030082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082P04AtanArgument = N3.frac (7106362238549279099899) (5851776678550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5851776678550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5851776678549999999999 rfl
  have hInt7 : (0 : Int) * 5851776678550000000000 ≤ (7106362238549279099899 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7106362238549279099899 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G030082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G030082P04AtanPositive.lo = N3.frac (13003836110751610921183034284135126802600814749235919735339499283092761260065417226407041195821401049746413985915317864099889548998384238668222529311868259236086561512041060859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6300cd32907e3d5c
  have hBridge10 : q11EdgeS004G030082P04AtanPositive.hi = N3.frac (13003836110765021417650257291288871199184549434213525084580619465093173705951290037086583236786541461648134951346777835498095046062065193623119354069899702492619439559328032261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_df4901d7b2ab1801
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (969676544734 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (13003836110751610921183034284135126802600814749235919735339499283092761260065417226407041195821401049746413985915317864099889548998384238668222529311868259236086561512041060859 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8236179371431332182772661559346766997084806908133783218901101922381504174260038378658043508793941281328969547522393279819467716317708952769767060967996600143018649228970819584 rfl
  have hInt13 : (13003836110751610921183034284135126802600814749235919735339499283092761260065417226407041195821401049746413985915317864099889548998384238668222529311868259236086561512041060859 : Int) * 1099511627776 < ((969676544734 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6508808621836838870701751430013153384075057188267202125326384045207530511644818153813646622088093994557199521130201060041551415793231800238951291558347591856981350771029180415 rfl
  have hBridge14 : (rdn q11EdgeS004G030082P04AtanPositive.lo) = N3.frac (969676544734) 1099511627776 := root129_rdn_cert (969676544734 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((969676544736 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (13003836110765021417650257291288871199184549434213525084580619465093173705951290037086583236786541461648134951346777835498095046062065193623119354069899702492619439559328032261 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8236188178123827155309442751207863580962374462361815499592480234137997881118728009993161740372248442733579791097127701797483696995508651598018212822695495977612876039151681535 rfl
  have hInt17 : (13003836110765021417650257291288871199184549434213525084580619465093173705951290037086583236786541461648134951346777835498095046062065193623119354069899702492619439559328032261 : Int) * 1099511627776 ≤ (969676544736 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6508799815144343898164970238152056800197489634039169844635005733451036804786128522478528390509786833152589277555466638063535435115432101410700139703648696022387123960848318464 rfl
  have hBridge18 : (rup q11EdgeS004G030082P04AtanPositive.hi) = N3.frac (969676544736) 1099511627776 := root129_rup_cert (969676544736 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G030082P04AtanValue.lo = N3.frac (484838272367) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G030082P04AtanValue.hi = N3.frac (30302392023) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (969676544734 : Int) * 549755813888 = (484838272367 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G030082P04AtanPositive.lo) = q11EdgeS004G030082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (969676544736 : Int) * 34359738368 = (30302392023 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G030082P04AtanPositive.hi) = q11EdgeS004G030082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G030082P04 : EV := ⟨⟨((64764133451 : Rat) / 549755813888), ((64764133453 : Rat) / 549755813888)⟩, ⟨((207982586701 : Rat) / 549755813888), ((415965173403 : Rat) / 1099511627776)⟩, ⟨((484838272367 : Rat) / 549755813888), ((30302392023 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS004G030082P04AtU_exact : edge q11EdgeS004G030082P04U q11EdgeS004G030082Y = q11EdgeS004G030082P04 := by
  refine q11Edge082_exact q11EdgeS004G030082P04U q11EdgeS004G030082Y q11EdgeS004G030082P04LogArgument q11EdgeS004G030082P04AtanArgument q11EdgeS004G030082P04LogValue q11EdgeS004G030082P04AtanValue q11EdgeS004G030082P04
    q11EdgeS004G030082P04LogArgument_exact q11EdgeS004G030082P04AtanArgument_exact q11EdgeS004G030082P04LogValue_exact q11EdgeS004G030082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082P04U = N3.frac (7106362238549279099899) (6305973962953478005000) := rfl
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
  have hInt18 : (0 : Int) * 6305973962953478005000 ≤ (7106362238549279099899 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7106362238549279099899 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G030082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1261194792590695601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1261194792590695600 rfl
  have hInt22 : (0 : Int) * 1261194792590695601 ≤ (1170355335710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1170355335710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G030082P04LogValue.lo = N3.frac (207982586701) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G030082P04LogValue.hi = N3.frac (415965173403) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (207982586701 : Int) * (549755813888 : Int) = (207982586701 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P04LogValue.lo) = N3.frac (207982586701) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (415965173403 : Int) * (1099511627776 : Int) = (415965173403 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P04LogValue.hi) = N3.frac (415965173403) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G030082P04AtanValue.lo = N3.frac (484838272367) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G030082P04AtanValue.hi = N3.frac (30302392023) (34359738368) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((207982586701 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-341773227187 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P04LogValue.lo) - (1 : Rat)) = N3.frac (-341773227187) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3466745848360026060919081533440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7106362238549279099899 : Int) * (-341773227187 : Int) * (3466745848360026060919081533440000 : Int) = (-2428764355828820655104851795754113 : Int) * 6305973962953478005000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G030082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P04LogValue.lo) - (1 : Rat))) = N3.frac (-2428764355828820655104851795754113) (3466745848360026060919081533440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (5416790388062540720186064896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1170355335710000000 : Int) * (484838272367 : Int) * (5416790388062540720186064896 : Int) = (4433070773602630479106015625 : Int) * 1261194792590695601 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G030082Y * q11EdgeS004G030082P04AtanValue.lo) = N3.frac (4433070773602630479106015625) (5416790388062540720186064896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3466745848360026060919081533440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (5416790388062540720186064896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3466745848360026060919081533440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2428764355828820655104851795754113 : Int) * 5416790388062540720186064896 + (4433070773602630479106015625 : Int) * 3466745848360026060919081533440000) * (3466745848360026060919081533440000 : Int) = (408400939276862851522998204245887 : Int) * 3466745848360026060919081533440000 * 5416790388062540720186064896 := rfl
  have hBridge57 : ((q11EdgeS004G030082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082P04AtanValue.lo)) = N3.frac (408400939276862851522998204245887) (3466745848360026060919081533440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((415965173403 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-683546454373 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P04LogValue.hi) - (1 : Rat)) = N3.frac (-683546454373) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (6933491696720052121838163066880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7106362238549279099899 : Int) * (-683546454373 : Int) * (6933491696720052121838163066880000 : Int) = (-4857528711650534947971154312408327 : Int) * 6305973962953478005000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G030082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P04LogValue.hi) - (1 : Rat))) = N3.frac (-4857528711650534947971154312408327) (6933491696720052121838163066880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (338549399253908795011629056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1170355335710000000 : Int) * (30302392023 : Int) * (338549399253908795011629056 : Int) = (277066923350735867510390625 : Int) * 1261194792590695601 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS004G030082Y * q11EdgeS004G030082P04AtanValue.hi) = N3.frac (277066923350735867510390625) (338549399253908795011629056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6933491696720052121838163066880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (338549399253908795011629056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (6933491696720052121838163066880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4857528711650534947971154312408327 : Int) * 338549399253908795011629056 + (277066923350735867510390625 : Int) * 6933491696720052121838163066880000) * (6933491696720052121838163066880000 : Int) = (816801878572535618641645687591673 : Int) * 6933491696720052121838163066880000 * 338549399253908795011629056 := rfl
  have hBridge77 : ((q11EdgeS004G030082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082P04AtanValue.hi)) = N3.frac (816801878572535618641645687591673) (6933491696720052121838163066880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3466745848360026060919081533440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (129528266902 : Int) * 3466745848360026060919081533440000 ≤ (408400939276862851522998204245887 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1772931606354251962204371720077312 rfl
  have hInt80 : (408400939276862851522998204245887 : Int) * 1099511627776 < ((129528266902 : Int)+1) * 3466745848360026060919081533440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1693814242005774098714709813362687 rfl
  have hBridge81 : (rdn ((q11EdgeS004G030082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082P04AtanValue.lo))) = N3.frac (129528266902) 1099511627776 := root129_rdn_cert (129528266902 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6933491696720052121838163066880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((129528266906 : Int)-1) * 6933491696720052121838163066880000 < (816801878572535618641645687591673 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3427109037449855045625139846709247 rfl
  have hInt84 : (816801878572535618641645687591673 : Int) * 1099511627776 ≤ (129528266906 : Int) * 6933491696720052121838163066880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3506382659270197076213023220170752 rfl
  have hBridge85 : (rup ((q11EdgeS004G030082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082P04AtanValue.hi))) = N3.frac (129528266906) 1099511627776 := root129_rup_cert (129528266906 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G030082P04.g.lo = N3.frac (64764133451) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (129528266902 : Int) * 549755813888 = (64764133451 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G030082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082P04AtanValue.lo))) = q11EdgeS004G030082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G030082P04.g.hi = N3.frac (64764133453) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (129528266906 : Int) * 549755813888 = (64764133453 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G030082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082P04AtanValue.hi))) = q11EdgeS004G030082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G030082P04.l.lo = N3.frac (207982586701) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (207982586701 : Int) * 549755813888 = (207982586701 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P04LogValue.lo) = q11EdgeS004G030082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G030082P04.l.hi = N3.frac (415965173403) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (415965173403 : Int) * 1099511627776 = (415965173403 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P04LogValue.hi) = q11EdgeS004G030082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G030082P04.a.lo = N3.frac (484838272367) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (484838272367 : Int) * 549755813888 = (484838272367 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G030082P04AtanValue.lo = q11EdgeS004G030082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G030082P04.a.hi = N3.frac (30302392023) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (30302392023 : Int) * 34359738368 = (30302392023 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS004G030082P04AtanValue.hi = q11EdgeS004G030082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G030082P04_exact : edge (q11EdgeS004G030082X - pinnedEdge 4) q11EdgeS004G030082Y = q11EdgeS004G030082P04 := by
  rw [q11EdgeS004G030082P04U_exact]
  exact q11EdgeS004G030082P04AtU_exact

end Li2Lean.P0.Q11Data
end
