/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G014.Coordinates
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
def q11EdgeS004G014082F03U : Rat := ((31554049375172410454541 : Rat) / 5603632866192731045000)
def q11EdgeS004G014082F03LogArgument : Rat := ((1011485587538824890981158039288585034227520681 : Rat) / 31400701299075361992158195195706792025000000)
def q11EdgeS004G014082F03AtanArgument : Rat := ((457305063408295803689 : Rat) / 57657768850000000000)
theorem q11EdgeS004G014082F03U_exact : q11EdgeS004G014082X + frequencyEdge 3 = q11EdgeS004G014082F03U := by
  have hBridge1 : q11EdgeS004G014082X = N3.frac (11941334343497851797041) (5603632866192731045000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11941334343497851797041 : Int) * 2 + (7 : Int) * 5603632866192731045000) * (5603632866192731045000 : Int) = (31554049375172410454541 : Int) * 5603632866192731045000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G014082X + frequencyEdge 3) = N3.frac (31554049375172410454541) (5603632866192731045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G014082F03U = N3.frac (31554049375172410454541) (5603632866192731045000) := rfl
  have hInt9 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (31554049375172410454541 : Int) * 5603632866192731045000 = (31554049375172410454541 : Int) * 5603632866192731045000 := rfl
  have hBridge12 : (q11EdgeS004G014082X + frequencyEdge 3) = q11EdgeS004G014082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G014082F03LogArgument_exact : q11EdgeS004G014082F03U ^ 2 + q11EdgeS004G014082Y ^ 2 = q11EdgeS004G014082F03LogArgument := by
  have hBridge1 : q11EdgeS004G014082F03U = N3.frac (31554049375172410454541) (5603632866192731045000) := rfl
  have hInt2 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31554049375172410454541 : Int) * (31554049375172410454541 : Int) * (31400701299075361992158195195706792025000000 : Int) = (995658031970818386615735539288585034227520681 : Int) * 5603632866192731045000 * 5603632866192731045000 := rfl
  have hBridge6 : (q11EdgeS004G014082F03U * q11EdgeS004G014082F03U) = N3.frac (995658031970818386615735539288585034227520681) (31400701299075361992158195195706792025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F03U ^ 2) = (q11EdgeS004G014082F03U * q11EdgeS004G014082F03U) := pow_two q11EdgeS004G014082F03U
  have hBridge8 : (q11EdgeS004G014082F03U ^ 2) = N3.frac (995658031970818386615735539288585034227520681) (31400701299075361992158195195706792025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082Y = N3.frac (795677210130000000) (1120726573238546209) := rfl
  have hInt10 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1256028051963014479686327807828271681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (795677210130000000 : Int) * (795677210130000000 : Int) * (1256028051963014479686327807828271681 : Int) = (633102222720260174616900000000000000 : Int) * 1120726573238546209 * 1120726573238546209 := rfl
  have hBridge14 : (q11EdgeS004G014082Y * q11EdgeS004G014082Y) = N3.frac (633102222720260174616900000000000000) (1256028051963014479686327807828271681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G014082Y ^ 2) = (q11EdgeS004G014082Y * q11EdgeS004G014082Y) := pow_two q11EdgeS004G014082Y
  have hBridge16 : (q11EdgeS004G014082Y ^ 2) = N3.frac (633102222720260174616900000000000000) (1256028051963014479686327807828271681) := hBridge15.trans hBridge14
  have hInt17 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1256028051963014479686327807828271681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((995658031970818386615735539288585034227520681 : Int) * 1256028051963014479686327807828271681 + (633102222720260174616900000000000000 : Int) * 31400701299075361992158195195706792025000000) * (31400701299075361992158195195706792025000000 : Int) = (1011485587538824890981158039288585034227520681 : Int) * 31400701299075361992158195195706792025000000 * 1256028051963014479686327807828271681 := rfl
  have hBridge21 : ((q11EdgeS004G014082F03U ^ 2) + (q11EdgeS004G014082Y ^ 2)) = N3.frac (1011485587538824890981158039288585034227520681) (31400701299075361992158195195706792025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G014082F03LogArgument = N3.frac (1011485587538824890981158039288585034227520681) (31400701299075361992158195195706792025000000) := rfl
  have hInt23 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1011485587538824890981158039288585034227520681 : Int) * 31400701299075361992158195195706792025000000 = (1011485587538824890981158039288585034227520681 : Int) * 31400701299075361992158195195706792025000000 := rfl
  have hBridge26 : ((q11EdgeS004G014082F03U ^ 2) + (q11EdgeS004G014082Y ^ 2)) = q11EdgeS004G014082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G014082F03AtanArgument_exact : q11EdgeS004G014082F03U / q11EdgeS004G014082Y = q11EdgeS004G014082F03AtanArgument := by
  have hBridge1 : q11EdgeS004G014082F03U = N3.frac (31554049375172410454541) (5603632866192731045000) := rfl
  have hBridge2 : q11EdgeS004G014082Y = N3.frac (795677210130000000) (1120726573238546209) := rfl
  have hInt3 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57657768850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (795677210130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31554049375172410454541 : Int) * 1120726573238546209 * (57657768850000000000 : Int) = (457305063408295803689 : Int) * 5603632866192731045000 * (795677210130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G014082F03U / q11EdgeS004G014082Y) = N3.frac (457305063408295803689) (57657768850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G014082F03AtanArgument = N3.frac (457305063408295803689) (57657768850000000000) := rfl
  have hInt10 : (57657768850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (57657768850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (457305063408295803689 : Int) * 57657768850000000000 = (457305063408295803689 : Int) * 57657768850000000000 := rfl
  have hBridge13 : (q11EdgeS004G014082F03U / q11EdgeS004G014082Y) = q11EdgeS004G014082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G014082F03LogK : Int := 5
def q11EdgeS004G014082F03LogDown : Rat := ((1106802673603 : Rat) / 1099511627776)
def q11EdgeS004G014082F03LogUp : Rat := ((276700668401 : Rat) / 274877906944)
def q11EdgeS004G014082F03LogY : Rat := ((7291045827 : Rat) / 2206314301379)
theorem q11EdgeS004G014082F03LogK_exact : logRed q11EdgeS004G014082F03LogArgument = q11EdgeS004G014082F03LogK := by
  have hBridge1 : q11EdgeS004G014082F03LogArgument = N3.frac (1011485587538824890981158039288585034227520681) (31400701299075361992158195195706792025000000) := rfl
  have hInt2 : (31400701299075361992158195195706792025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (12207488470250290877938615729846240412669721 : Int) * 1011485587538824890981158039288585034227520681 + (-393230027893298726399581395911679779615756558 : Int) * 31400701299075361992158195195706792025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G014082F03LogArgument.num = (1011485587538824890981158039288585034227520681 : Int) ∧ q11EdgeS004G014082F03LogArgument.den = (31400701299075361992158195195706792025000000 : Nat) := N3.canonical hInt2 (12207488470250290877938615729846240412669721) (-393230027893298726399581395911679779615756558) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1011485587538824890981158039288585034227520681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1011485587538824890981158039288585034227520681 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1011485587538824890981158039288585034227520681 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 31400701299075361992158195195706792025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (31400701299075361992158195195706792025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 31400701299075361992158195195706792025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1004822441570411583749062246262617344800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1011485587538824890981158039288585034227520681 : Int) * 1 * (1004822441570411583749062246262617344800000000 : Int) = (1011485587538824890981158039288585034227520681 : Int) * 31400701299075361992158195195706792025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G014082F03LogArgument / pow2z (5 : Int)) = N3.frac (1011485587538824890981158039288585034227520681) (1004822441570411583749062246262617344800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1004822441570411583749062246262617344800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1004822441570411583749062246262617344799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1011485587538824890981158039288585034227520681 : Int) * 3 ≤ (4 : Int) * 1004822441570411583749062246262617344800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 984833003665171662052774867184714276517437957 rfl
  have hBridge42 : (q11EdgeS004G014082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1004822441570411583749062246262617344800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1004822441570411583749062246262617344799999999 rfl
  have hInt45 : (2 : Int) * 1004822441570411583749062246262617344800000000 ≤ (1011485587538824890981158039288585034227520681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1024811879475651505445349625340520413082562043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G014082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G014082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G014082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1011485587538824890981158039288585034227520681 : Int) - (Nat.log2 31400701299075361992158195195706792025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G014082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS004G014082F03LogDown_exact : rdn (q11EdgeS004G014082F03LogArgument / pow2z q11EdgeS004G014082F03LogK) = q11EdgeS004G014082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G014082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G014082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G014082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082F03LogArgument = N3.frac (1011485587538824890981158039288585034227520681) (31400701299075361992158195195706792025000000) := rfl
  have hInt10 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1004822441570411583749062246262617344800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1011485587538824890981158039288585034227520681 : Int) * 1 * (1004822441570411583749062246262617344800000000 : Int) = (1011485587538824890981158039288585034227520681 : Int) * 31400701299075361992158195195706792025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082F03LogArgument / pow2z q11EdgeS004G014082F03LogK) = N3.frac (1011485587538824890981158039288585034227520681) (1004822441570411583749062246262617344800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1004822441570411583749062246262617344800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1106802673603 : Int) * 1004822441570411583749062246262617344800000000 ≤ (1011485587538824890981158039288585034227520681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 351306610335177116167020302133029388614035456 rfl
  have hInt18 : (1011485587538824890981158039288585034227520681 : Int) * 1099511627776 < ((1106802673603 : Int)+1) * 1004822441570411583749062246262617344800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 653515831235234467582041944129587956185964543 rfl
  have hBridge19 : (rdn (q11EdgeS004G014082F03LogArgument / pow2z q11EdgeS004G014082F03LogK)) = N3.frac (1106802673603) 1099511627776 := root129_rdn_cert (1106802673603 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G014082F03LogDown = N3.frac (1106802673603) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1106802673603 : Int) * 1099511627776 = (1106802673603 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G014082F03LogArgument / pow2z q11EdgeS004G014082F03LogK)) = q11EdgeS004G014082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G014082F03LogUp_exact : rup (q11EdgeS004G014082F03LogArgument / pow2z q11EdgeS004G014082F03LogK) = q11EdgeS004G014082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G014082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G014082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G014082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082F03LogArgument = N3.frac (1011485587538824890981158039288585034227520681) (31400701299075361992158195195706792025000000) := rfl
  have hInt10 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1004822441570411583749062246262617344800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1011485587538824890981158039288585034227520681 : Int) * 1 * (1004822441570411583749062246262617344800000000 : Int) = (1011485587538824890981158039288585034227520681 : Int) * 31400701299075361992158195195706792025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082F03LogArgument / pow2z q11EdgeS004G014082F03LogK) = N3.frac (1011485587538824890981158039288585034227520681) (1004822441570411583749062246262617344800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1004822441570411583749062246262617344800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1106802673604 : Int)-1) * 1004822441570411583749062246262617344800000000 < (1011485587538824890981158039288585034227520681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 351306610335177116167020302133029388614035455 rfl
  have hInt18 : (1011485587538824890981158039288585034227520681 : Int) * 1099511627776 ≤ (1106802673604 : Int) * 1004822441570411583749062246262617344800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 653515831235234467582041944129587956185964544 rfl
  have hBridge19 : (rup (q11EdgeS004G014082F03LogArgument / pow2z q11EdgeS004G014082F03LogK)) = N3.frac (1106802673604) 1099511627776 := root129_rup_cert (1106802673604 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G014082F03LogUp = N3.frac (276700668401) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1106802673604 : Int) * 274877906944 = (276700668401 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G014082F03LogArgument / pow2z q11EdgeS004G014082F03LogK)) = q11EdgeS004G014082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G014082F03LogY_exact : logCoordinate q11EdgeS004G014082F03LogDown = q11EdgeS004G014082F03LogY := by
  have hBridge1 : q11EdgeS004G014082F03LogDown = N3.frac (1106802673603) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1106802673603 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (7291045827 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G014082F03LogDown - (1 : Rat)) = N3.frac (7291045827) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1106802673603 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2206314301379 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G014082F03LogDown + (1 : Rat)) = N3.frac (2206314301379) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2206314301379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2206314301379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7291045827 : Int) * 1099511627776 * (2206314301379 : Int) = (7291045827 : Int) * 1099511627776 * (2206314301379 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G014082F03LogDown - (1 : Rat)) / (q11EdgeS004G014082F03LogDown + (1 : Rat))) = N3.frac (7291045827) (2206314301379) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G014082F03LogDown = ((q11EdgeS004G014082F03LogDown - (1 : Rat)) / (q11EdgeS004G014082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G014082F03LogDown = N3.frac (7291045827) (2206314301379) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G014082F03LogY = N3.frac (7291045827) (2206314301379) := rfl
  have hInt23 : (2206314301379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2206314301379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7291045827 : Int) * 2206314301379 = (7291045827 : Int) * 2206314301379 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G014082F03LogDown = q11EdgeS004G014082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G014082F03LogH0 : Rat := ((1052291619010953001569811513657974831195761448764177378384493303245970289891246318360447203479504566271966305121891887881023212 : Rat) / 1052287788461996976867097513174474750713316517241145354905205311454544995789203093138035649185836623890380817131411850827017385)
def q11EdgeS004G014082F03LogH1 : Rat := ((216173580562941410924920067373503544050815845698060611469201384870554097251747806596619762250450548289 : Rat) / 648516492357851495170844874549190508089365974681288851282063584920715020084709351955599469476458585955)
def q11EdgeS004G014082F03LogH2 : Rat := ((8881746908276420753079173080946951682508901987785114299245586890640226493792 : Rat) / 44408388135259860124889414823295292850945689468154099659448933330878343322585)
def q11EdgeS004G014082F03LogH3 : Rat := ((260654900499501967333898520005917774883333007899495 : Rat) / 1824568805892770657324328996581705634744594495551837)
def q11EdgeS004G014082F03LogH4 : Rat := ((53546529195307815981343412 : Rat) / 481914456850480979288862459)
def q11EdgeS004G014082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G014082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G014082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G014082F03LogP1 : Rat := ((53159349251414113929 : Rat) / 4867822796469504841301641)
def q11EdgeS004G014082F03LogP2 : Rat := ((2825916412833822314964001124704191817041 : Rat) / 23695698777828190354861415540022151100579149292881)
def q11EdgeS004G014082F03LogP3 : Rat := ((150223877545136510415192859463444554865090484222415497664089 : Rat) / 115346462688986649675037441099468293119339453164036622492075151508774917721)
def q11EdgeS004G014082F03LogP4 : Rat := ((7985803572323578073792467587907994495872728094984929288522138823355505217995681 : Rat) / 561486140569568394087311579696268838172611233490293377733388385212740277129618486541644562317280161)
def q11EdgeS004G014082F03LogP5 : Rat := ((424520121154339556900256787174175074544517763338659987345450217619718575128608481718189123963940649 : Rat) / 2733215034966225913940513021232401949904718226600377545208325484297519469582345696462430257625549672442547576964706106044201)
def q11EdgeS004G014082F03LogP6 : Rat := ((22567213384696169474816117090283234554776593976146688194022493149235288309486187208318853938735898459316379415480199921 : Rat) / 13304806454861789285200640527146885825980116201177679049472628701944174971782310363061966188578719446352862757301529680945347107999218644010319833841)
theorem q11EdgeS004G014082F03LogH6_exact : hsum (q11EdgeS004G014082F03LogY ^ 2) 6 0 = q11EdgeS004G014082F03LogH6 := by
  have hBridge1 : q11EdgeS004G014082F03LogY = N3.frac (7291045827) (2206314301379) := rfl
  have hInt2 : (2206314301379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2206314301379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4867822796469504841301641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7291045827 : Int) * (7291045827 : Int) * (4867822796469504841301641 : Int) = (53159349251414113929 : Int) * 2206314301379 * 2206314301379 := rfl
  have hBridge6 : (q11EdgeS004G014082F03LogY * q11EdgeS004G014082F03LogY) = N3.frac (53159349251414113929) (4867822796469504841301641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F03LogY ^ 2) = (q11EdgeS004G014082F03LogY * q11EdgeS004G014082F03LogY) := pow_two q11EdgeS004G014082F03LogY
  have hBridge8 : (q11EdgeS004G014082F03LogY ^ 2) = N3.frac (53159349251414113929) (4867822796469504841301641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G014082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G014082F03LogH5_exact : hsum (q11EdgeS004G014082F03LogY ^ 2) 5 1 = q11EdgeS004G014082F03LogH5 := by
  have hBridge1 : q11EdgeS004G014082F03LogY = N3.frac (7291045827) (2206314301379) := rfl
  have hInt2 : (2206314301379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2206314301379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4867822796469504841301641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7291045827 : Int) * (7291045827 : Int) * (4867822796469504841301641 : Int) = (53159349251414113929 : Int) * 2206314301379 * 2206314301379 := rfl
  have hBridge6 : (q11EdgeS004G014082F03LogY * q11EdgeS004G014082F03LogY) = N3.frac (53159349251414113929) (4867822796469504841301641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F03LogY ^ 2) = (q11EdgeS004G014082F03LogY * q11EdgeS004G014082F03LogY) := pow_two q11EdgeS004G014082F03LogY
  have hBridge8 : (q11EdgeS004G014082F03LogY ^ 2) = N3.frac (53159349251414113929) (4867822796469504841301641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4867822796469504841301641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53159349251414113929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4867822796469504841301641 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G014082F03LogY ^ 2) * q11EdgeS004G014082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G014082F03LogY ^ 2) * q11EdgeS004G014082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G014082F03LogY ^ 2) * q11EdgeS004G014082F03LogH6)) = q11EdgeS004G014082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082F03LogY ^ 2) 5 0 q11EdgeS004G014082F03LogH6 q11EdgeS004G014082F03LogH5 q11EdgeS004G014082F03LogH6_exact hBridge32
theorem q11EdgeS004G014082F03LogH4_exact : hsum (q11EdgeS004G014082F03LogY ^ 2) 4 2 = q11EdgeS004G014082F03LogH4 := by
  have hBridge1 : q11EdgeS004G014082F03LogY = N3.frac (7291045827) (2206314301379) := rfl
  have hInt2 : (2206314301379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2206314301379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4867822796469504841301641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7291045827 : Int) * (7291045827 : Int) * (4867822796469504841301641 : Int) = (53159349251414113929 : Int) * 2206314301379 * 2206314301379 := rfl
  have hBridge6 : (q11EdgeS004G014082F03LogY * q11EdgeS004G014082F03LogY) = N3.frac (53159349251414113929) (4867822796469504841301641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F03LogY ^ 2) = (q11EdgeS004G014082F03LogY * q11EdgeS004G014082F03LogY) := pow_two q11EdgeS004G014082F03LogY
  have hBridge8 : (q11EdgeS004G014082F03LogY ^ 2) = N3.frac (53159349251414113929) (4867822796469504841301641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082F03LogH4 = N3.frac (53546529195307815981343412) (481914456850480979288862459) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4867822796469504841301641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53546050761164553254318051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53159349251414113929 : Int) * (1 : Int) * (53546050761164553254318051 : Int) = (53159349251414113929 : Int) * 4867822796469504841301641 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G014082F03LogY ^ 2) * q11EdgeS004G014082F03LogH5) = N3.frac (53159349251414113929) (53546050761164553254318051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53546050761164553254318051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (481914456850480979288862459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 53546050761164553254318051 + (53159349251414113929 : Int) * 9) * (481914456850480979288862459 : Int) = (53546529195307815981343412 : Int) * 9 * 53546050761164553254318051 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G014082F03LogY ^ 2) * q11EdgeS004G014082F03LogH5)) = N3.frac (53546529195307815981343412) (481914456850480979288862459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (481914456850480979288862459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (481914456850480979288862459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53546529195307815981343412 : Int) * 481914456850480979288862459 = (53546529195307815981343412 : Int) * 481914456850480979288862459 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G014082F03LogY ^ 2) * q11EdgeS004G014082F03LogH5)) = q11EdgeS004G014082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082F03LogY ^ 2) 4 1 q11EdgeS004G014082F03LogH5 q11EdgeS004G014082F03LogH4 q11EdgeS004G014082F03LogH5_exact hBridge32
theorem q11EdgeS004G014082F03LogH3_exact : hsum (q11EdgeS004G014082F03LogY ^ 2) 3 3 = q11EdgeS004G014082F03LogH3 := by
  have hBridge1 : q11EdgeS004G014082F03LogY = N3.frac (7291045827) (2206314301379) := rfl
  have hInt2 : (2206314301379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2206314301379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4867822796469504841301641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7291045827 : Int) * (7291045827 : Int) * (4867822796469504841301641 : Int) = (53159349251414113929 : Int) * 2206314301379 * 2206314301379 := rfl
  have hBridge6 : (q11EdgeS004G014082F03LogY * q11EdgeS004G014082F03LogY) = N3.frac (53159349251414113929) (4867822796469504841301641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F03LogY ^ 2) = (q11EdgeS004G014082F03LogY * q11EdgeS004G014082F03LogY) := pow_two q11EdgeS004G014082F03LogY
  have hBridge8 : (q11EdgeS004G014082F03LogY ^ 2) = N3.frac (53159349251414113929) (4867822796469504841301641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082F03LogH3 = N3.frac (260654900499501967333898520005917774883333007899495) (1824568805892770657324328996581705634744594495551837) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082F03LogH4 = N3.frac (53546529195307815981343412) (481914456850480979288862459) := rfl
  have hInt19 : (4867822796469504841301641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (481914456850480979288862459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (260652686556110093903475570940243662106370642221691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53159349251414113929 : Int) * (53546529195307815981343412 : Int) * (260652686556110093903475570940243662106370642221691 : Int) = (316277627410490060421295096301825280337953972 : Int) * 4867822796469504841301641 * 481914456850480979288862459 := rfl
  have hBridge23 : ((q11EdgeS004G014082F03LogY ^ 2) * q11EdgeS004G014082F03LogH4) = N3.frac (316277627410490060421295096301825280337953972) (260652686556110093903475570940243662106370642221691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (260652686556110093903475570940243662106370642221691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1824568805892770657324328996581705634744594495551837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 260652686556110093903475570940243662106370642221691 + (316277627410490060421295096301825280337953972 : Int) * 7) * (1824568805892770657324328996581705634744594495551837 : Int) = (260654900499501967333898520005917774883333007899495 : Int) * 7 * 260652686556110093903475570940243662106370642221691 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G014082F03LogY ^ 2) * q11EdgeS004G014082F03LogH4)) = N3.frac (260654900499501967333898520005917774883333007899495) (1824568805892770657324328996581705634744594495551837) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1824568805892770657324328996581705634744594495551837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1824568805892770657324328996581705634744594495551837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (260654900499501967333898520005917774883333007899495 : Int) * 1824568805892770657324328996581705634744594495551837 = (260654900499501967333898520005917774883333007899495 : Int) * 1824568805892770657324328996581705634744594495551837 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G014082F03LogY ^ 2) * q11EdgeS004G014082F03LogH4)) = q11EdgeS004G014082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082F03LogY ^ 2) 3 2 q11EdgeS004G014082F03LogH4 q11EdgeS004G014082F03LogH3 q11EdgeS004G014082F03LogH4_exact hBridge32
theorem q11EdgeS004G014082F03LogH2_exact : hsum (q11EdgeS004G014082F03LogY ^ 2) 2 4 = q11EdgeS004G014082F03LogH2 := by
  have hBridge1 : q11EdgeS004G014082F03LogY = N3.frac (7291045827) (2206314301379) := rfl
  have hInt2 : (2206314301379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2206314301379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4867822796469504841301641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7291045827 : Int) * (7291045827 : Int) * (4867822796469504841301641 : Int) = (53159349251414113929 : Int) * 2206314301379 * 2206314301379 := rfl
  have hBridge6 : (q11EdgeS004G014082F03LogY * q11EdgeS004G014082F03LogY) = N3.frac (53159349251414113929) (4867822796469504841301641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F03LogY ^ 2) = (q11EdgeS004G014082F03LogY * q11EdgeS004G014082F03LogY) := pow_two q11EdgeS004G014082F03LogY
  have hBridge8 : (q11EdgeS004G014082F03LogY ^ 2) = N3.frac (53159349251414113929) (4867822796469504841301641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082F03LogH2 = N3.frac (8881746908276420753079173080946951682508901987785114299245586890640226493792) (44408388135259860124889414823295292850945689468154099659448933330878343322585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082F03LogH3 = N3.frac (260654900499501967333898520005917774883333007899495) (1824568805892770657324328996581705634744594495551837) := rfl
  have hInt19 : (4867822796469504841301641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1824568805892770657324328996581705634744594495551837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8881677627051972024977882964659058570189137893630819931889786666175668664517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53159349251414113929 : Int) * (260654900499501967333898520005917774883333007899495 : Int) * (8881677627051972024977882964659058570189137893630819931889786666175668664517 : Int) = (13856244889745620258023257578622463952818830858873471160044892911565855 : Int) * 4867822796469504841301641 * 1824568805892770657324328996581705634744594495551837 := rfl
  have hBridge23 : ((q11EdgeS004G014082F03LogY ^ 2) * q11EdgeS004G014082F03LogH3) = N3.frac (13856244889745620258023257578622463952818830858873471160044892911565855) (8881677627051972024977882964659058570189137893630819931889786666175668664517) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8881677627051972024977882964659058570189137893630819931889786666175668664517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (44408388135259860124889414823295292850945689468154099659448933330878343322585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8881677627051972024977882964659058570189137893630819931889786666175668664517 + (13856244889745620258023257578622463952818830858873471160044892911565855 : Int) * 5) * (44408388135259860124889414823295292850945689468154099659448933330878343322585 : Int) = (8881746908276420753079173080946951682508901987785114299245586890640226493792 : Int) * 5 * 8881677627051972024977882964659058570189137893630819931889786666175668664517 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G014082F03LogY ^ 2) * q11EdgeS004G014082F03LogH3)) = N3.frac (8881746908276420753079173080946951682508901987785114299245586890640226493792) (44408388135259860124889414823295292850945689468154099659448933330878343322585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (44408388135259860124889414823295292850945689468154099659448933330878343322585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44408388135259860124889414823295292850945689468154099659448933330878343322585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8881746908276420753079173080946951682508901987785114299245586890640226493792 : Int) * 44408388135259860124889414823295292850945689468154099659448933330878343322585 = (8881746908276420753079173080946951682508901987785114299245586890640226493792 : Int) * 44408388135259860124889414823295292850945689468154099659448933330878343322585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G014082F03LogY ^ 2) * q11EdgeS004G014082F03LogH3)) = q11EdgeS004G014082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082F03LogY ^ 2) 2 3 q11EdgeS004G014082F03LogH3 q11EdgeS004G014082F03LogH2 q11EdgeS004G014082F03LogH3_exact hBridge32
theorem q11EdgeS004G014082F03LogH1_exact : hsum (q11EdgeS004G014082F03LogY ^ 2) 1 5 = q11EdgeS004G014082F03LogH1 := by
  have hBridge1 : q11EdgeS004G014082F03LogY = N3.frac (7291045827) (2206314301379) := rfl
  have hInt2 : (2206314301379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2206314301379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4867822796469504841301641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7291045827 : Int) * (7291045827 : Int) * (4867822796469504841301641 : Int) = (53159349251414113929 : Int) * 2206314301379 * 2206314301379 := rfl
  have hBridge6 : (q11EdgeS004G014082F03LogY * q11EdgeS004G014082F03LogY) = N3.frac (53159349251414113929) (4867822796469504841301641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F03LogY ^ 2) = (q11EdgeS004G014082F03LogY * q11EdgeS004G014082F03LogY) := pow_two q11EdgeS004G014082F03LogY
  have hBridge8 : (q11EdgeS004G014082F03LogY ^ 2) = N3.frac (53159349251414113929) (4867822796469504841301641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082F03LogH1 = N3.frac (216173580562941410924920067373503544050815845698060611469201384870554097251747806596619762250450548289) (648516492357851495170844874549190508089365974681288851282063584920715020084709351955599469476458585955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082F03LogH2 = N3.frac (8881746908276420753079173080946951682508901987785114299245586890640226493792) (44408388135259860124889414823295292850945689468154099659448933330878343322585) := rfl
  have hInt19 : (4867822796469504841301641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (44408388135259860124889414823295292850945689468154099659448933330878343322585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (216172164119283831723614958183063502696455324893762950427354528306905006694903117318533156492152861985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53159349251414113929 : Int) * (8881746908276420753079173080946951682508901987785114299245586890640226493792 : Int) * (216172164119283831723614958183063502696455324893762950427354528306905006694903117318533156492152861985 : Int) = (472147885859733768369730146680451453506934765887013948952187883030185614896426028868586099228768 : Int) * 4867822796469504841301641 * 44408388135259860124889414823295292850945689468154099659448933330878343322585 := rfl
  have hBridge23 : ((q11EdgeS004G014082F03LogY ^ 2) * q11EdgeS004G014082F03LogH2) = N3.frac (472147885859733768369730146680451453506934765887013948952187883030185614896426028868586099228768) (216172164119283831723614958183063502696455324893762950427354528306905006694903117318533156492152861985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (216172164119283831723614958183063502696455324893762950427354528306905006694903117318533156492152861985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (648516492357851495170844874549190508089365974681288851282063584920715020084709351955599469476458585955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 216172164119283831723614958183063502696455324893762950427354528306905006694903117318533156492152861985 + (472147885859733768369730146680451453506934765887013948952187883030185614896426028868586099228768 : Int) * 3) * (648516492357851495170844874549190508089365974681288851282063584920715020084709351955599469476458585955 : Int) = (216173580562941410924920067373503544050815845698060611469201384870554097251747806596619762250450548289 : Int) * 3 * 216172164119283831723614958183063502696455324893762950427354528306905006694903117318533156492152861985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G014082F03LogY ^ 2) * q11EdgeS004G014082F03LogH2)) = N3.frac (216173580562941410924920067373503544050815845698060611469201384870554097251747806596619762250450548289) (648516492357851495170844874549190508089365974681288851282063584920715020084709351955599469476458585955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (648516492357851495170844874549190508089365974681288851282063584920715020084709351955599469476458585955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (648516492357851495170844874549190508089365974681288851282063584920715020084709351955599469476458585955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (216173580562941410924920067373503544050815845698060611469201384870554097251747806596619762250450548289 : Int) * 648516492357851495170844874549190508089365974681288851282063584920715020084709351955599469476458585955 = (216173580562941410924920067373503544050815845698060611469201384870554097251747806596619762250450548289 : Int) * 648516492357851495170844874549190508089365974681288851282063584920715020084709351955599469476458585955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G014082F03LogY ^ 2) * q11EdgeS004G014082F03LogH2)) = q11EdgeS004G014082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082F03LogY ^ 2) 1 4 q11EdgeS004G014082F03LogH2 q11EdgeS004G014082F03LogH1 q11EdgeS004G014082F03LogH2_exact hBridge32
theorem q11EdgeS004G014082F03LogH0_exact : hsum (q11EdgeS004G014082F03LogY ^ 2) 0 6 = q11EdgeS004G014082F03LogH0 := by
  have hBridge1 : q11EdgeS004G014082F03LogY = N3.frac (7291045827) (2206314301379) := rfl
  have hInt2 : (2206314301379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2206314301379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4867822796469504841301641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7291045827 : Int) * (7291045827 : Int) * (4867822796469504841301641 : Int) = (53159349251414113929 : Int) * 2206314301379 * 2206314301379 := rfl
  have hBridge6 : (q11EdgeS004G014082F03LogY * q11EdgeS004G014082F03LogY) = N3.frac (53159349251414113929) (4867822796469504841301641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F03LogY ^ 2) = (q11EdgeS004G014082F03LogY * q11EdgeS004G014082F03LogY) := pow_two q11EdgeS004G014082F03LogY
  have hBridge8 : (q11EdgeS004G014082F03LogY ^ 2) = N3.frac (53159349251414113929) (4867822796469504841301641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082F03LogH0 = N3.frac (1052291619010953001569811513657974831195761448764177378384493303245970289891246318360447203479504566271966305121891887881023212) (1052287788461996976867097513174474750713316517241145354905205311454544995789203093138035649185836623890380817131411850827017385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082F03LogH1 = N3.frac (216173580562941410924920067373503544050815845698060611469201384870554097251747806596619762250450548289) (648516492357851495170844874549190508089365974681288851282063584920715020084709351955599469476458585955) := rfl
  have hInt19 : (4867822796469504841301641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (648516492357851495170844874549190508089365974681288851282063584920715020084709351955599469476458585955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1052287788461996976867097513174474750713316517241145354905205311454544995789203093138035649185836623890380817131411850827017385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53159349251414113929 : Int) * (216173580562941410924920067373503544050815845698060611469201384870554097251747806596619762250450548289 : Int) * (1052287788461996976867097513174474750713316517241145354905205311454544995789203093138035649185836623890380817131411850827017385 : Int) = (3830548956024702714000483500080482444931523032023479287991791425294102043225222411554293667942381585487990480037054005827 : Int) * 4867822796469504841301641 * 648516492357851495170844874549190508089365974681288851282063584920715020084709351955599469476458585955 := rfl
  have hBridge23 : ((q11EdgeS004G014082F03LogY ^ 2) * q11EdgeS004G014082F03LogH1) = N3.frac (3830548956024702714000483500080482444931523032023479287991791425294102043225222411554293667942381585487990480037054005827) (1052287788461996976867097513174474750713316517241145354905205311454544995789203093138035649185836623890380817131411850827017385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1052287788461996976867097513174474750713316517241145354905205311454544995789203093138035649185836623890380817131411850827017385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1052287788461996976867097513174474750713316517241145354905205311454544995789203093138035649185836623890380817131411850827017385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1052287788461996976867097513174474750713316517241145354905205311454544995789203093138035649185836623890380817131411850827017385 + (3830548956024702714000483500080482444931523032023479287991791425294102043225222411554293667942381585487990480037054005827 : Int) * 1) * (1052287788461996976867097513174474750713316517241145354905205311454544995789203093138035649185836623890380817131411850827017385 : Int) = (1052291619010953001569811513657974831195761448764177378384493303245970289891246318360447203479504566271966305121891887881023212 : Int) * 1 * 1052287788461996976867097513174474750713316517241145354905205311454544995789203093138035649185836623890380817131411850827017385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G014082F03LogY ^ 2) * q11EdgeS004G014082F03LogH1)) = N3.frac (1052291619010953001569811513657974831195761448764177378384493303245970289891246318360447203479504566271966305121891887881023212) (1052287788461996976867097513174474750713316517241145354905205311454544995789203093138035649185836623890380817131411850827017385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1052287788461996976867097513174474750713316517241145354905205311454544995789203093138035649185836623890380817131411850827017385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1052287788461996976867097513174474750713316517241145354905205311454544995789203093138035649185836623890380817131411850827017385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1052291619010953001569811513657974831195761448764177378384493303245970289891246318360447203479504566271966305121891887881023212 : Int) * 1052287788461996976867097513174474750713316517241145354905205311454544995789203093138035649185836623890380817131411850827017385 = (1052291619010953001569811513657974831195761448764177378384493303245970289891246318360447203479504566271966305121891887881023212 : Int) * 1052287788461996976867097513174474750713316517241145354905205311454544995789203093138035649185836623890380817131411850827017385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G014082F03LogY ^ 2) * q11EdgeS004G014082F03LogH1)) = q11EdgeS004G014082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082F03LogY ^ 2) 0 5 q11EdgeS004G014082F03LogH1 q11EdgeS004G014082F03LogH0 q11EdgeS004G014082F03LogH1_exact hBridge32
theorem q11EdgeS004G014082F03LogP0_exact : (q11EdgeS004G014082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G014082F03LogP0 := by
  have hBridge1 : q11EdgeS004G014082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G014082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G014082F03LogP1_exact : (q11EdgeS004G014082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G014082F03LogP1 := by
  have hBridge1 : q11EdgeS004G014082F03LogP1 = N3.frac (53159349251414113929) (4867822796469504841301641) := rfl
  have hBridge2 : q11EdgeS004G014082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G014082F03LogY = N3.frac (7291045827) (2206314301379) := rfl
  have hInt4 : (2206314301379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2206314301379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4867822796469504841301641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7291045827 : Int) * (7291045827 : Int) * (4867822796469504841301641 : Int) = (53159349251414113929 : Int) * 2206314301379 * 2206314301379 := rfl
  have hBridge8 : (q11EdgeS004G014082F03LogY * q11EdgeS004G014082F03LogY) = N3.frac (53159349251414113929) (4867822796469504841301641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082F03LogY ^ 2) = (q11EdgeS004G014082F03LogY * q11EdgeS004G014082F03LogY) := pow_two q11EdgeS004G014082F03LogY
  have hBridge10 : (q11EdgeS004G014082F03LogY ^ 2) = N3.frac (53159349251414113929) (4867822796469504841301641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4867822796469504841301641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4867822796469504841301641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (53159349251414113929 : Int) * (4867822796469504841301641 : Int) = (53159349251414113929 : Int) * 1 * 4867822796469504841301641 := rfl
  have hBridge15 : (q11EdgeS004G014082F03LogP0 * (q11EdgeS004G014082F03LogY ^ 2)) = N3.frac (53159349251414113929) (4867822796469504841301641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4867822796469504841301641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4867822796469504841301641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (53159349251414113929 : Int) * 4867822796469504841301641 = (53159349251414113929 : Int) * 4867822796469504841301641 := rfl
  have hBridge19 : (q11EdgeS004G014082F03LogP0 * (q11EdgeS004G014082F03LogY ^ 2)) = q11EdgeS004G014082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082F03LogY ^ 2) 0 q11EdgeS004G014082F03LogP0 q11EdgeS004G014082F03LogP1 q11EdgeS004G014082F03LogP0_exact hBridge19
theorem q11EdgeS004G014082F03LogP2_exact : (q11EdgeS004G014082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G014082F03LogP2 := by
  have hBridge1 : q11EdgeS004G014082F03LogP2 = N3.frac (2825916412833822314964001124704191817041) (23695698777828190354861415540022151100579149292881) := rfl
  have hBridge2 : q11EdgeS004G014082F03LogP1 = N3.frac (53159349251414113929) (4867822796469504841301641) := rfl
  have hBridge3 : q11EdgeS004G014082F03LogY = N3.frac (7291045827) (2206314301379) := rfl
  have hInt4 : (2206314301379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2206314301379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4867822796469504841301641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7291045827 : Int) * (7291045827 : Int) * (4867822796469504841301641 : Int) = (53159349251414113929 : Int) * 2206314301379 * 2206314301379 := rfl
  have hBridge8 : (q11EdgeS004G014082F03LogY * q11EdgeS004G014082F03LogY) = N3.frac (53159349251414113929) (4867822796469504841301641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082F03LogY ^ 2) = (q11EdgeS004G014082F03LogY * q11EdgeS004G014082F03LogY) := pow_two q11EdgeS004G014082F03LogY
  have hBridge10 : (q11EdgeS004G014082F03LogY ^ 2) = N3.frac (53159349251414113929) (4867822796469504841301641) := hBridge9.trans hBridge8
  have hInt11 : (4867822796469504841301641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4867822796469504841301641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23695698777828190354861415540022151100579149292881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53159349251414113929 : Int) * (53159349251414113929 : Int) * (23695698777828190354861415540022151100579149292881 : Int) = (2825916412833822314964001124704191817041 : Int) * 4867822796469504841301641 * 4867822796469504841301641 := rfl
  have hBridge15 : (q11EdgeS004G014082F03LogP1 * (q11EdgeS004G014082F03LogY ^ 2)) = N3.frac (2825916412833822314964001124704191817041) (23695698777828190354861415540022151100579149292881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (23695698777828190354861415540022151100579149292881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (23695698777828190354861415540022151100579149292881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2825916412833822314964001124704191817041 : Int) * 23695698777828190354861415540022151100579149292881 = (2825916412833822314964001124704191817041 : Int) * 23695698777828190354861415540022151100579149292881 := rfl
  have hBridge19 : (q11EdgeS004G014082F03LogP1 * (q11EdgeS004G014082F03LogY ^ 2)) = q11EdgeS004G014082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082F03LogY ^ 2) 1 q11EdgeS004G014082F03LogP1 q11EdgeS004G014082F03LogP2 q11EdgeS004G014082F03LogP1_exact hBridge19
theorem q11EdgeS004G014082F03LogP3_exact : (q11EdgeS004G014082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G014082F03LogP3 := by
  have hBridge1 : q11EdgeS004G014082F03LogP3 = N3.frac (150223877545136510415192859463444554865090484222415497664089) (115346462688986649675037441099468293119339453164036622492075151508774917721) := rfl
  have hBridge2 : q11EdgeS004G014082F03LogP2 = N3.frac (2825916412833822314964001124704191817041) (23695698777828190354861415540022151100579149292881) := rfl
  have hBridge3 : q11EdgeS004G014082F03LogY = N3.frac (7291045827) (2206314301379) := rfl
  have hInt4 : (2206314301379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2206314301379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4867822796469504841301641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7291045827 : Int) * (7291045827 : Int) * (4867822796469504841301641 : Int) = (53159349251414113929 : Int) * 2206314301379 * 2206314301379 := rfl
  have hBridge8 : (q11EdgeS004G014082F03LogY * q11EdgeS004G014082F03LogY) = N3.frac (53159349251414113929) (4867822796469504841301641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082F03LogY ^ 2) = (q11EdgeS004G014082F03LogY * q11EdgeS004G014082F03LogY) := pow_two q11EdgeS004G014082F03LogY
  have hBridge10 : (q11EdgeS004G014082F03LogY ^ 2) = N3.frac (53159349251414113929) (4867822796469504841301641) := hBridge9.trans hBridge8
  have hInt11 : (23695698777828190354861415540022151100579149292881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4867822796469504841301641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (115346462688986649675037441099468293119339453164036622492075151508774917721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2825916412833822314964001124704191817041 : Int) * (53159349251414113929 : Int) * (115346462688986649675037441099468293119339453164036622492075151508774917721 : Int) = (150223877545136510415192859463444554865090484222415497664089 : Int) * 23695698777828190354861415540022151100579149292881 * 4867822796469504841301641 := rfl
  have hBridge15 : (q11EdgeS004G014082F03LogP2 * (q11EdgeS004G014082F03LogY ^ 2)) = N3.frac (150223877545136510415192859463444554865090484222415497664089) (115346462688986649675037441099468293119339453164036622492075151508774917721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (115346462688986649675037441099468293119339453164036622492075151508774917721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (115346462688986649675037441099468293119339453164036622492075151508774917721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (150223877545136510415192859463444554865090484222415497664089 : Int) * 115346462688986649675037441099468293119339453164036622492075151508774917721 = (150223877545136510415192859463444554865090484222415497664089 : Int) * 115346462688986649675037441099468293119339453164036622492075151508774917721 := rfl
  have hBridge19 : (q11EdgeS004G014082F03LogP2 * (q11EdgeS004G014082F03LogY ^ 2)) = q11EdgeS004G014082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082F03LogY ^ 2) 2 q11EdgeS004G014082F03LogP2 q11EdgeS004G014082F03LogP3 q11EdgeS004G014082F03LogP2_exact hBridge19
theorem q11EdgeS004G014082F03LogP4_exact : (q11EdgeS004G014082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G014082F03LogP4 := by
  have hBridge1 : q11EdgeS004G014082F03LogP4 = N3.frac (7985803572323578073792467587907994495872728094984929288522138823355505217995681) (561486140569568394087311579696268838172611233490293377733388385212740277129618486541644562317280161) := rfl
  have hBridge2 : q11EdgeS004G014082F03LogP3 = N3.frac (150223877545136510415192859463444554865090484222415497664089) (115346462688986649675037441099468293119339453164036622492075151508774917721) := rfl
  have hBridge3 : q11EdgeS004G014082F03LogY = N3.frac (7291045827) (2206314301379) := rfl
  have hInt4 : (2206314301379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2206314301379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4867822796469504841301641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7291045827 : Int) * (7291045827 : Int) * (4867822796469504841301641 : Int) = (53159349251414113929 : Int) * 2206314301379 * 2206314301379 := rfl
  have hBridge8 : (q11EdgeS004G014082F03LogY * q11EdgeS004G014082F03LogY) = N3.frac (53159349251414113929) (4867822796469504841301641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082F03LogY ^ 2) = (q11EdgeS004G014082F03LogY * q11EdgeS004G014082F03LogY) := pow_two q11EdgeS004G014082F03LogY
  have hBridge10 : (q11EdgeS004G014082F03LogY ^ 2) = N3.frac (53159349251414113929) (4867822796469504841301641) := hBridge9.trans hBridge8
  have hInt11 : (115346462688986649675037441099468293119339453164036622492075151508774917721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4867822796469504841301641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (561486140569568394087311579696268838172611233490293377733388385212740277129618486541644562317280161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (150223877545136510415192859463444554865090484222415497664089 : Int) * (53159349251414113929 : Int) * (561486140569568394087311579696268838172611233490293377733388385212740277129618486541644562317280161 : Int) = (7985803572323578073792467587907994495872728094984929288522138823355505217995681 : Int) * 115346462688986649675037441099468293119339453164036622492075151508774917721 * 4867822796469504841301641 := rfl
  have hBridge15 : (q11EdgeS004G014082F03LogP3 * (q11EdgeS004G014082F03LogY ^ 2)) = N3.frac (7985803572323578073792467587907994495872728094984929288522138823355505217995681) (561486140569568394087311579696268838172611233490293377733388385212740277129618486541644562317280161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (561486140569568394087311579696268838172611233490293377733388385212740277129618486541644562317280161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (561486140569568394087311579696268838172611233490293377733388385212740277129618486541644562317280161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7985803572323578073792467587907994495872728094984929288522138823355505217995681 : Int) * 561486140569568394087311579696268838172611233490293377733388385212740277129618486541644562317280161 = (7985803572323578073792467587907994495872728094984929288522138823355505217995681 : Int) * 561486140569568394087311579696268838172611233490293377733388385212740277129618486541644562317280161 := rfl
  have hBridge19 : (q11EdgeS004G014082F03LogP3 * (q11EdgeS004G014082F03LogY ^ 2)) = q11EdgeS004G014082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082F03LogY ^ 2) 3 q11EdgeS004G014082F03LogP3 q11EdgeS004G014082F03LogP4 q11EdgeS004G014082F03LogP3_exact hBridge19
theorem q11EdgeS004G014082F03LogP5_exact : (q11EdgeS004G014082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G014082F03LogP5 := by
  have hBridge1 : q11EdgeS004G014082F03LogP5 = N3.frac (424520121154339556900256787174175074544517763338659987345450217619718575128608481718189123963940649) (2733215034966225913940513021232401949904718226600377545208325484297519469582345696462430257625549672442547576964706106044201) := rfl
  have hBridge2 : q11EdgeS004G014082F03LogP4 = N3.frac (7985803572323578073792467587907994495872728094984929288522138823355505217995681) (561486140569568394087311579696268838172611233490293377733388385212740277129618486541644562317280161) := rfl
  have hBridge3 : q11EdgeS004G014082F03LogY = N3.frac (7291045827) (2206314301379) := rfl
  have hInt4 : (2206314301379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2206314301379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4867822796469504841301641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7291045827 : Int) * (7291045827 : Int) * (4867822796469504841301641 : Int) = (53159349251414113929 : Int) * 2206314301379 * 2206314301379 := rfl
  have hBridge8 : (q11EdgeS004G014082F03LogY * q11EdgeS004G014082F03LogY) = N3.frac (53159349251414113929) (4867822796469504841301641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082F03LogY ^ 2) = (q11EdgeS004G014082F03LogY * q11EdgeS004G014082F03LogY) := pow_two q11EdgeS004G014082F03LogY
  have hBridge10 : (q11EdgeS004G014082F03LogY ^ 2) = N3.frac (53159349251414113929) (4867822796469504841301641) := hBridge9.trans hBridge8
  have hInt11 : (561486140569568394087311579696268838172611233490293377733388385212740277129618486541644562317280161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4867822796469504841301641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2733215034966225913940513021232401949904718226600377545208325484297519469582345696462430257625549672442547576964706106044201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7985803572323578073792467587907994495872728094984929288522138823355505217995681 : Int) * (53159349251414113929 : Int) * (2733215034966225913940513021232401949904718226600377545208325484297519469582345696462430257625549672442547576964706106044201 : Int) = (424520121154339556900256787174175074544517763338659987345450217619718575128608481718189123963940649 : Int) * 561486140569568394087311579696268838172611233490293377733388385212740277129618486541644562317280161 * 4867822796469504841301641 := rfl
  have hBridge15 : (q11EdgeS004G014082F03LogP4 * (q11EdgeS004G014082F03LogY ^ 2)) = N3.frac (424520121154339556900256787174175074544517763338659987345450217619718575128608481718189123963940649) (2733215034966225913940513021232401949904718226600377545208325484297519469582345696462430257625549672442547576964706106044201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2733215034966225913940513021232401949904718226600377545208325484297519469582345696462430257625549672442547576964706106044201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2733215034966225913940513021232401949904718226600377545208325484297519469582345696462430257625549672442547576964706106044201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (424520121154339556900256787174175074544517763338659987345450217619718575128608481718189123963940649 : Int) * 2733215034966225913940513021232401949904718226600377545208325484297519469582345696462430257625549672442547576964706106044201 = (424520121154339556900256787174175074544517763338659987345450217619718575128608481718189123963940649 : Int) * 2733215034966225913940513021232401949904718226600377545208325484297519469582345696462430257625549672442547576964706106044201 := rfl
  have hBridge19 : (q11EdgeS004G014082F03LogP4 * (q11EdgeS004G014082F03LogY ^ 2)) = q11EdgeS004G014082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082F03LogY ^ 2) 4 q11EdgeS004G014082F03LogP4 q11EdgeS004G014082F03LogP5 q11EdgeS004G014082F03LogP4_exact hBridge19
theorem q11EdgeS004G014082F03LogP6_exact : (q11EdgeS004G014082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G014082F03LogP6 := by
  have hBridge1 : q11EdgeS004G014082F03LogP6 = N3.frac (22567213384696169474816117090283234554776593976146688194022493149235288309486187208318853938735898459316379415480199921) (13304806454861789285200640527146885825980116201177679049472628701944174971782310363061966188578719446352862757301529680945347107999218644010319833841) := rfl
  have hBridge2 : q11EdgeS004G014082F03LogP5 = N3.frac (424520121154339556900256787174175074544517763338659987345450217619718575128608481718189123963940649) (2733215034966225913940513021232401949904718226600377545208325484297519469582345696462430257625549672442547576964706106044201) := rfl
  have hBridge3 : q11EdgeS004G014082F03LogY = N3.frac (7291045827) (2206314301379) := rfl
  have hInt4 : (2206314301379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2206314301379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4867822796469504841301641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7291045827 : Int) * (7291045827 : Int) * (4867822796469504841301641 : Int) = (53159349251414113929 : Int) * 2206314301379 * 2206314301379 := rfl
  have hBridge8 : (q11EdgeS004G014082F03LogY * q11EdgeS004G014082F03LogY) = N3.frac (53159349251414113929) (4867822796469504841301641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082F03LogY ^ 2) = (q11EdgeS004G014082F03LogY * q11EdgeS004G014082F03LogY) := pow_two q11EdgeS004G014082F03LogY
  have hBridge10 : (q11EdgeS004G014082F03LogY ^ 2) = N3.frac (53159349251414113929) (4867822796469504841301641) := hBridge9.trans hBridge8
  have hInt11 : (2733215034966225913940513021232401949904718226600377545208325484297519469582345696462430257625549672442547576964706106044201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4867822796469504841301641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13304806454861789285200640527146885825980116201177679049472628701944174971782310363061966188578719446352862757301529680945347107999218644010319833841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (424520121154339556900256787174175074544517763338659987345450217619718575128608481718189123963940649 : Int) * (53159349251414113929 : Int) * (13304806454861789285200640527146885825980116201177679049472628701944174971782310363061966188578719446352862757301529680945347107999218644010319833841 : Int) = (22567213384696169474816117090283234554776593976146688194022493149235288309486187208318853938735898459316379415480199921 : Int) * 2733215034966225913940513021232401949904718226600377545208325484297519469582345696462430257625549672442547576964706106044201 * 4867822796469504841301641 := rfl
  have hBridge15 : (q11EdgeS004G014082F03LogP5 * (q11EdgeS004G014082F03LogY ^ 2)) = N3.frac (22567213384696169474816117090283234554776593976146688194022493149235288309486187208318853938735898459316379415480199921) (13304806454861789285200640527146885825980116201177679049472628701944174971782310363061966188578719446352862757301529680945347107999218644010319833841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13304806454861789285200640527146885825980116201177679049472628701944174971782310363061966188578719446352862757301529680945347107999218644010319833841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13304806454861789285200640527146885825980116201177679049472628701944174971782310363061966188578719446352862757301529680945347107999218644010319833841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22567213384696169474816117090283234554776593976146688194022493149235288309486187208318853938735898459316379415480199921 : Int) * 13304806454861789285200640527146885825980116201177679049472628701944174971782310363061966188578719446352862757301529680945347107999218644010319833841 = (22567213384696169474816117090283234554776593976146688194022493149235288309486187208318853938735898459316379415480199921 : Int) * 13304806454861789285200640527146885825980116201177679049472628701944174971782310363061966188578719446352862757301529680945347107999218644010319833841 := rfl
  have hBridge19 : (q11EdgeS004G014082F03LogP5 * (q11EdgeS004G014082F03LogY ^ 2)) = q11EdgeS004G014082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082F03LogY ^ 2) 5 q11EdgeS004G014082F03LogP5 q11EdgeS004G014082F03LogP6 q11EdgeS004G014082F03LogP5_exact hBridge19
def q11EdgeS004G014082F03LogPositive : QI := ⟨((1908941951011 : Rat) / 549755813888), ((477235487753 : Rat) / 137438953472)⟩
theorem q11EdgeS004G014082F03LogPositive_exact : logPos q11EdgeS004G014082F03LogArgument q11EdgeS004G014082F03LogK = q11EdgeS004G014082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G014082F03LogArgument q11EdgeS004G014082F03LogK q11EdgeS004G014082F03LogDown q11EdgeS004G014082F03LogUp q11EdgeS004G014082F03LogY q11EdgeS004G014082F03LogH0 q11EdgeS004G014082F03LogP6 q11EdgeS004G014082F03LogPositive
    q11EdgeS004G014082F03LogDown_exact q11EdgeS004G014082F03LogUp_exact q11EdgeS004G014082F03LogY_exact q11EdgeS004G014082F03LogH0_exact q11EdgeS004G014082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082F03LogDown = N3.frac (1106802673603) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G014082F03LogUp = N3.frac (276700668401) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G014082F03LogY = N3.frac (7291045827) (2206314301379) := rfl
  have hBridge7 : q11EdgeS004G014082F03LogH0 = N3.frac (1052291619010953001569811513657974831195761448764177378384493303245970289891246318360447203479504566271966305121891887881023212) (1052287788461996976867097513174474750713316517241145354905205311454544995789203093138035649185836623890380817131411850827017385) := rfl
  have hBridge8 : q11EdgeS004G014082F03LogP6 = N3.frac (22567213384696169474816117090283234554776593976146688194022493149235288309486187208318853938735898459316379415480199921) (13304806454861789285200640527146885825980116201177679049472628701944174971782310363061966188578719446352862757301529680945347107999218644010319833841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1106802673603 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1106802673602 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G014082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2206314301379 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2206314301378 rfl
  have hInt15 : (0 : Int) * 2206314301379 ≤ (7291045827 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7291045827 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G014082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2206314301379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1052287788461996976867097513174474750713316517241145354905205311454544995789203093138035649185836623890380817131411850827017385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2321677596850183796907740273911009508155326113648999022181469067512394548698976119187990992145845860980337533627554092493332225164562473915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7291045827 : Int) * (1052291619010953001569811513657974831195761448764177378384493303245970289891246318360447203479504566271966305121891887881023212 : Int) * (2321677596850183796907740273911009508155326113648999022181469067512394548698976119187990992145845860980337533627554092493332225164562473915 : Int) = (7672306417576882749388698685832530898260885931099529781758059900140977236677551753311052064783061647944664876043578575480086162342736324 : Int) * 2206314301379 * 1052287788461996976867097513174474750713316517241145354905205311454544995789203093138035649185836623890380817131411850827017385 := rfl
  have hBridge21 : (q11EdgeS004G014082F03LogY * q11EdgeS004G014082F03LogH0) = N3.frac (7672306417576882749388698685832530898260885931099529781758059900140977236677551753311052064783061647944664876043578575480086162342736324) (2321677596850183796907740273911009508155326113648999022181469067512394548698976119187990992145845860980337533627554092493332225164562473915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2321677596850183796907740273911009508155326113648999022181469067512394548698976119187990992145845860980337533627554092493332225164562473915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2321677596850183796907740273911009508155326113648999022181469067512394548698976119187990992145845860980337533627554092493332225164562473915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (7672306417576882749388698685832530898260885931099529781758059900140977236677551753311052064783061647944664876043578575480086162342736324 : Int) * (2321677596850183796907740273911009508155326113648999022181469067512394548698976119187990992145845860980337533627554092493332225164562473915 : Int) = (15344612835153765498777397371665061796521771862199059563516119800281954473355103506622104129566123295889329752087157150960172324685472648 : Int) * 1 * 2321677596850183796907740273911009508155326113648999022181469067512394548698976119187990992145845860980337533627554092493332225164562473915 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G014082F03LogY * q11EdgeS004G014082F03LogH0)) = N3.frac (15344612835153765498777397371665061796521771862199059563516119800281954473355103506622104129566123295889329752087157150960172324685472648) (2321677596850183796907740273911009508155326113648999022181469067512394548698976119187990992145845860980337533627554092493332225164562473915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2206314301379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (13304806454861789285200640527146885825980116201177679049472628701944174971782310363061966188578719446352862757301529680945347107999218644010319833841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (29354584758441198324779358988495395685262797444346570369085887572912626021926425127149613778640176764226458063892392089262966272865954145037500507067253277166739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7291045827 : Int) * (22567213384696169474816117090283234554776593976146688194022493149235288309486187208318853938735898459316379415480199921 : Int) * (29354584758441198324779358988495395685262797444346570369085887572912626021926425127149613778640176764226458063892392089262966272865954145037500507067253277166739 : Int) = (164538586975507552112242832103452959548666088427057648496897865019868037070021149759353959695442886116894417409985610835132779667 : Int) * 2206314301379 * 13304806454861789285200640527146885825980116201177679049472628701944174971782310363061966188578719446352862757301529680945347107999218644010319833841 := rfl
  have hBridge31 : (q11EdgeS004G014082F03LogY * q11EdgeS004G014082F03LogP6) = N3.frac (164538586975507552112242832103452959548666088427057648496897865019868037070021149759353959695442886116894417409985610835132779667) (29354584758441198324779358988495395685262797444346570369085887572912626021926425127149613778640176764226458063892392089262966272865954145037500507067253277166739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2206314301379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2206314301379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4867822796469504841301641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (7291045827 : Int) * (7291045827 : Int) * (4867822796469504841301641 : Int) = (53159349251414113929 : Int) * 2206314301379 * 2206314301379 := rfl
  have hBridge36 : (q11EdgeS004G014082F03LogY * q11EdgeS004G014082F03LogY) = N3.frac (53159349251414113929) (4867822796469504841301641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G014082F03LogY ^ 2) = (q11EdgeS004G014082F03LogY * q11EdgeS004G014082F03LogY) := pow_two q11EdgeS004G014082F03LogY
  have hBridge38 : (q11EdgeS004G014082F03LogY ^ 2) = N3.frac (53159349251414113929) (4867822796469504841301641) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4867822796469504841301641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4867822796469504841301641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4867822796469504841301641 - (53159349251414113929 : Int) * 1) * (4867822796469504841301641 : Int) = (4867769637120253427187712 : Int) * 1 * 4867822796469504841301641 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G014082F03LogY ^ 2)) = N3.frac (4867769637120253427187712) (4867822796469504841301641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (29354584758441198324779358988495395685262797444346570369085887572912626021926425127149613778640176764226458063892392089262966272865954145037500507067253277166739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4867822796469504841301641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29354264189947120031955943760633882585625100427364817002289300815256594496196835161115461095703772823630894321864951855340037586940774408957725127140174565736448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4867769637120253427187712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (164538586975507552112242832103452959548666088427057648496897865019868037070021149759353959695442886116894417409985610835132779667 : Int) * 4867822796469504841301641 * (29354264189947120031955943760633882585625100427364817002289300815256594496196835161115461095703772823630894321864951855340037586940774408957725127140174565736448 : Int) = (164538586975507552112242832103452959548666088427057648496897865019868037070021149759353959695442886116894417409985610835132779667 : Int) * 29354584758441198324779358988495395685262797444346570369085887572912626021926425127149613778640176764226458063892392089262966272865954145037500507067253277166739 * (4867769637120253427187712 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G014082F03LogY * q11EdgeS004G014082F03LogP6) / ((1 : Rat) - (q11EdgeS004G014082F03LogY ^ 2))) = N3.frac (164538586975507552112242832103452959548666088427057648496897865019868037070021149759353959695442886116894417409985610835132779667) (29354264189947120031955943760633882585625100427364817002289300815256594496196835161115461095703772823630894321864951855340037586940774408957725127140174565736448) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (29354264189947120031955943760633882585625100427364817002289300815256594496196835161115461095703772823630894321864951855340037586940774408957725127140174565736448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (14677132094973560015977971880316941292812550213682408501144650407628297248098417580557730547851886411815447160932475927670018793470387204478862563570087282868224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (164538586975507552112242832103452959548666088427057648496897865019868037070021149759353959695442886116894417409985610835132779667 : Int) * (14677132094973560015977971880316941292812550213682408501144650407628297248098417580557730547851886411815447160932475927670018793470387204478862563570087282868224 : Int) = (164538586975507552112242832103452959548666088427057648496897865019868037070021149759353959695442886116894417409985610835132779667 : Int) * 1 * 29354264189947120031955943760633882585625100427364817002289300815256594496196835161115461095703772823630894321864951855340037586940774408957725127140174565736448 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G014082F03LogY * q11EdgeS004G014082F03LogP6) / ((1 : Rat) - (q11EdgeS004G014082F03LogY ^ 2)))) = N3.frac (164538586975507552112242832103452959548666088427057648496897865019868037070021149759353959695442886116894417409985610835132779667) (14677132094973560015977971880316941292812550213682408501144650407628297248098417580557730547851886411815447160932475927670018793470387204478862563570087282868224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS004G014082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G014082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G014082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G014082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((276700668401 : Int) * 1099511627776 - (1106802673603 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G014082F03LogUp - q11EdgeS004G014082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1106802673603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1106802673603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1106802673603 : Int) = (1 : Int) * 1099511627776 * (1106802673603 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G014082F03LogUp - q11EdgeS004G014082F03LogDown) / q11EdgeS004G014082F03LogDown) = N3.frac (1) (1106802673603) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2321677596850183796907740273911009508155326113648999022181469067512394548698976119187990992145845860980337533627554092493332225164562473915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (14677132094973560015977971880316941292812550213682408501144650407628297248098417580557730547851886411815447160932475927670018793470387204478862563570087282868224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (513699623324074600559229015811092945248439257478884297540062764266990403683444615319520569174816024413540650632636657468450657771463552156760189724953054900387840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((15344612835153765498777397371665061796521771862199059563516119800281954473355103506622104129566123295889329752087157150960172324685472648 : Int) * 14677132094973560015977971880316941292812550213682408501144650407628297248098417580557730547851886411815447160932475927670018793470387204478862563570087282868224 - (164538586975507552112242832103452959548666088427057648496897865019868037070021149759353959695442886116894417409985610835132779667 : Int) * 2321677596850183796907740273911009508155326113648999022181469067512394548698976119187990992145845860980337533627554092493332225164562473915) * (513699623324074600559229015811092945248439257478884297540062764266990403683444615319520569174816024413540650632636657468450657771463552156760189724953054900387840 : Int) = (3395183656923964918339207722056492145829828711716164319954949347886435299129030111400643326436474953634125306999101884530244551481633733418078204822957813516263 : Int) * 2321677596850183796907740273911009508155326113648999022181469067512394548698976119187990992145845860980337533627554092493332225164562473915 * 14677132094973560015977971880316941292812550213682408501144650407628297248098417580557730547851886411815447160932475927670018793470387204478862563570087282868224 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G014082F03LogY * q11EdgeS004G014082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G014082F03LogY * q11EdgeS004G014082F03LogP6) / ((1 : Rat) - (q11EdgeS004G014082F03LogY ^ 2))))) = N3.frac (3395183656923964918339207722056492145829828711716164319954949347886435299129030111400643326436474953634125306999101884530244551481633733418078204822957813516263) (513699623324074600559229015811092945248439257478884297540062764266990403683444615319520569174816024413540650632636657468450657771463552156760189724953054900387840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G014082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (513699623324074600559229015811092945248439257478884297540062764266990403683444615319520569174816024413540650632636657468450657771463552156760189724953054900387840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (9798042742234699259934025112363680748909745359018026305009131703700836251896755510702525504585571754713833820965512418145192294530173342833713335513173196800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((3395183656923964918339207722056492145829828711716164319954949347886435299129030111400643326436474953634125306999101884530244551481633733418078204822957813516263 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 513699623324074600559229015811092945248439257478884297540062764266990403683444615319520569174816024413540650632636657468450657771463552156760189724953054900387840) * (9798042742234699259934025112363680748909745359018026305009131703700836251896755510702525504585571754713833820965512418145192294530173342833713335513173196800000000000000000000 : Int) = (34022186497990896511127391729676624168331419078179259606886866691041907210459454212864565065982573772284697725016306023482112052768671024166507098239496166524765706471276968203 : Int) * 513699623324074600559229015811092945248439257478884297540062764266990403683444615319520569174816024413540650632636657468450657771463552156760189724953054900387840 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G014082F03LogY * q11EdgeS004G014082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G014082F03LogY * q11EdgeS004G014082F03LogP6) / ((1 : Rat) - (q11EdgeS004G014082F03LogY ^ 2))))) + ((q11EdgeS004G014082F03LogK : Rat) * L2.lo)) = N3.frac (34022186497990896511127391729676624168331419078179259606886866691041907210459454212864565065982573772284697725016306023482112052768671024166507098239496166524765706471276968203) (9798042742234699259934025112363680748909745359018026305009131703700836251896755510702525504585571754713833820965512418145192294530173342833713335513173196800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2321677596850183796907740273911009508155326113648999022181469067512394548698976119187990992145845860980337533627554092493332225164562473915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (14677132094973560015977971880316941292812550213682408501144650407628297248098417580557730547851886411815447160932475927670018793470387204478862563570087282868224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (513699623324074600559229015811092945248439257478884297540062764266990403683444615319520569174816024413540650632636657468450657771463552156760189724953054900387840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((15344612835153765498777397371665061796521771862199059563516119800281954473355103506622104129566123295889329752087157150960172324685472648 : Int) * 14677132094973560015977971880316941292812550213682408501144650407628297248098417580557730547851886411815447160932475927670018793470387204478862563570087282868224 + (164538586975507552112242832103452959548666088427057648496897865019868037070021149759353959695442886116894417409985610835132779667 : Int) * 2321677596850183796907740273911009508155326113648999022181469067512394548698976119187990992145845860980337533627554092493332225164562473915) * (513699623324074600559229015811092945248439257478884297540062764266990403683444615319520569174816024413540650632636657468450657771463552156760189724953054900387840 : Int) = (3395183656923964918339207722068009846918114240364021318202191055054841925318924146795426176987865716229026787482256661708925553509816342636777197581417108092953 : Int) * 2321677596850183796907740273911009508155326113648999022181469067512394548698976119187990992145845860980337533627554092493332225164562473915 * 14677132094973560015977971880316941292812550213682408501144650407628297248098417580557730547851886411815447160932475927670018793470387204478862563570087282868224 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G014082F03LogY * q11EdgeS004G014082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G014082F03LogY * q11EdgeS004G014082F03LogP6) / ((1 : Rat) - (q11EdgeS004G014082F03LogY ^ 2))))) = N3.frac (3395183656923964918339207722068009846918114240364021318202191055054841925318924146795426176987865716229026787482256661708925553509816342636777197581417108092953) (513699623324074600559229015811092945248439257478884297540062764266990403683444615319520569174816024413540650632636657468450657771463552156760189724953054900387840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (513699623324074600559229015811092945248439257478884297540062764266990403683444615319520569174816024413540650632636657468450657771463552156760189724953054900387840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1106802673603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (513699623324074600559229015811092945248439257478884297540062764266990403683444615319520569174816024413540650632636657468450657771463552156760189724953054900387840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((3395183656923964918339207722068009846918114240364021318202191055054841925318924146795426176987865716229026787482256661708925553509816342636777197581417108092953 : Int) * 1106802673603 + (1 : Int) * 513699623324074600559229015811092945248439257478884297540062764266990403683444615319520569174816024413540650632636657468450657771463552156760189724953054900387840) * (513699623324074600559229015811092945248439257478884297540062764266990403683444615319520569174816024413540650632636657468450657771463552156760189724953054900387840 : Int) = (3395183657388094284463538172421247974892973544014798729522614852507892722570477923030982565321127418615482099082780866205060305939422556694421603975076597086233 : Int) * 513699623324074600559229015811092945248439257478884297540062764266990403683444615319520569174816024413540650632636657468450657771463552156760189724953054900387840 * 1106802673603 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G014082F03LogY * q11EdgeS004G014082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G014082F03LogY * q11EdgeS004G014082F03LogP6) / ((1 : Rat) - (q11EdgeS004G014082F03LogY ^ 2))))) + ((q11EdgeS004G014082F03LogUp - q11EdgeS004G014082F03LogDown) / q11EdgeS004G014082F03LogDown)) = N3.frac (3395183657388094284463538172421247974892973544014798729522614852507892722570477923030982565321127418615482099082780866205060305939422556694421603975076597086233) (513699623324074600559229015811092945248439257478884297540062764266990403683444615319520569174816024413540650632636657468450657771463552156760189724953054900387840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G014082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (513699623324074600559229015811092945248439257478884297540062764266990403683444615319520569174816024413540650632636657468450657771463552156760189724953054900387840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (9798042742234699259934025112363680748909745359018026305009131703700836251896755510702525504585571754713833820965512418145192294530173342833713335513173196800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((3395183657388094284463538172421247974892973544014798729522614852507892722570477923030982565321127418615482099082780866205060305939422556694421603975076597086233 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 513699623324074600559229015811092945248439257478884297540062764266990403683444615319520569174816024413540650632636657468450657771463552156760189724953054900387840) * (9798042742234699259934025112363680748909745359018026305009131703700836251896755510702525504585571754713833820965512418145192294530173342833713335513173196800000000000000000000 : Int) = (34022186497999749076295635682751749458856078996227242759959411967531467889154022115104656223081379687002924341646054541543607242580777578400412827304617560574482101823159240437 : Int) * 513699623324074600559229015811092945248439257478884297540062764266990403683444615319520569174816024413540650632636657468450657771463552156760189724953054900387840 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G014082F03LogY * q11EdgeS004G014082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G014082F03LogY * q11EdgeS004G014082F03LogP6) / ((1 : Rat) - (q11EdgeS004G014082F03LogY ^ 2))))) + ((q11EdgeS004G014082F03LogUp - q11EdgeS004G014082F03LogDown) / q11EdgeS004G014082F03LogDown)) + ((q11EdgeS004G014082F03LogK : Rat) * L2.hi)) = N3.frac (34022186497999749076295635682751749458856078996227242759959411967531467889154022115104656223081379687002924341646054541543607242580777578400412827304617560574482101823159240437) (9798042742234699259934025112363680748909745359018026305009131703700836251896755510702525504585571754713833820965512418145192294530173342833713335513173196800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (9798042742234699259934025112363680748909745359018026305009131703700836251896755510702525504585571754713833820965512418145192294530173342833713335513173196800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3817883902022 : Int) * 9798042742234699259934025112363680748909745359018026305009131703700836251896755510702525504585571754713833820965512418145192294530173342833713335513173196800000000000000000000 ≤ (34022186497990896511127391729676624168331419078179259606886866691041907210459454212864565065982573772284697725016306023482112052768671024166507098239496166524765706471276968203 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3268825936646335322358752216838986902751577085362182076344826867767686552569279591627388326031409757718369542507069577724596003536233164756223567869379009656356298218723606528 rfl
  have hInt114 : (34022186497990896511127391729676624168331419078179259606886866691041907210459454212864565065982573772284697725016306023482112052768671024166507098239496166524765706471276968203 : Int) * 1099511627776 < ((3817883902022 : Int)+1) * 9798042742234699259934025112363680748909745359018026305009131703700836251896755510702525504585571754713833820965512418145192294530173342833713335513173196800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6529216805588363937575272895524693846158168273655844228664304835933149699327475919075137178554161996995464278458442840420596290993940178077489767643794187143643701781276393471 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G014082F03LogY * q11EdgeS004G014082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G014082F03LogY * q11EdgeS004G014082F03LogP6) / ((1 : Rat) - (q11EdgeS004G014082F03LogY ^ 2))))) + ((q11EdgeS004G014082F03LogK : Rat) * L2.lo))) = N3.frac (3817883902022) 1099511627776 := root129_rdn_cert (3817883902022 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (9798042742234699259934025112363680748909745359018026305009131703700836251896755510702525504585571754713833820965512418145192294530173342833713335513173196800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3817883902024 : Int)-1) * 9798042742234699259934025112363680748909745359018026305009131703700836251896755510702525504585571754713833820965512418145192294530173342833713335513173196800000000000000000000 < (34022186497999749076295635682751749458856078996227242759959411967531467889154022115104656223081379687002924341646054541543607242580777578400412827304617560574482101823159240437 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3204281532540664211524696104389041715602548834963388539832540066654527221636788989256291779179821629628439920859869378282772746286172636446168911002200337359593747741631578111 rfl
  have hInt118 : (34022186497999749076295635682751749458856078996227242759959411967531467889154022115104656223081379687002924341646054541543607242580777578400412827304617560574482101823159240437 : Int) * 1099511627776 ≤ (3817883902024 : Int) * 9798042742234699259934025112363680748909745359018026305009131703700836251896755510702525504585571754713833820965512418145192294530173342833713335513173196800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6593761209694035048409329007974639033307196524054637765176591637046309030259966521446233725405750125085393900105643039862419548244000706387544424510972859440406252258368421888 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G014082F03LogY * q11EdgeS004G014082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G014082F03LogY * q11EdgeS004G014082F03LogP6) / ((1 : Rat) - (q11EdgeS004G014082F03LogY ^ 2))))) + ((q11EdgeS004G014082F03LogUp - q11EdgeS004G014082F03LogDown) / q11EdgeS004G014082F03LogDown)) + ((q11EdgeS004G014082F03LogK : Rat) * L2.hi))) = N3.frac (3817883902024) 1099511627776 := root129_rup_cert (3817883902024 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G014082F03LogPositive.lo = N3.frac (1908941951011) (549755813888) := rfl
  have hBridge121 : q11EdgeS004G014082F03LogPositive.hi = N3.frac (477235487753) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3817883902022 : Int) * 549755813888 = (1908941951011 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G014082F03LogY * q11EdgeS004G014082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G014082F03LogY * q11EdgeS004G014082F03LogP6) / ((1 : Rat) - (q11EdgeS004G014082F03LogY ^ 2))))) + ((q11EdgeS004G014082F03LogK : Rat) * L2.lo))) = q11EdgeS004G014082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3817883902024 : Int) * 137438953472 = (477235487753 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G014082F03LogY * q11EdgeS004G014082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G014082F03LogY * q11EdgeS004G014082F03LogP6) / ((1 : Rat) - (q11EdgeS004G014082F03LogY ^ 2))))) + ((q11EdgeS004G014082F03LogUp - q11EdgeS004G014082F03LogDown) / q11EdgeS004G014082F03LogDown)) + ((q11EdgeS004G014082F03LogK : Rat) * L2.hi))) = q11EdgeS004G014082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G014082F03LogValue : QI := ⟨((1908941951011 : Rat) / 549755813888), ((477235487753 : Rat) / 137438953472)⟩
theorem q11EdgeS004G014082F03LogValue_exact : logI q11EdgeS004G014082F03LogArgument = q11EdgeS004G014082F03LogValue := by
  refine q11LogI082_exact q11EdgeS004G014082F03LogArgument q11EdgeS004G014082F03LogK q11EdgeS004G014082F03LogPositive q11EdgeS004G014082F03LogValue q11EdgeS004G014082F03LogK_exact q11EdgeS004G014082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082F03LogArgument = N3.frac (1011485587538824890981158039288585034227520681) (31400701299075361992158195195706792025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (31400701299075361992158195195706792025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31400701299075361992158195195706792024999999 rfl
  have hInt7 : (0 : Int) * 31400701299075361992158195195706792025000000 < (1011485587538824890981158039288585034227520681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1011485587538824890981158039288585034227520680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G014082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G014082F03LogPositive.lo = N3.frac (1908941951011) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G014082F03LogPositive.hi = N3.frac (477235487753) (137438953472) := rfl
  have hBridge11 : q11EdgeS004G014082F03LogValue.lo = N3.frac (1908941951011) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G014082F03LogValue.hi = N3.frac (477235487753) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1908941951011 : Int) * 549755813888 = (1908941951011 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G014082F03LogPositive.lo = q11EdgeS004G014082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (477235487753 : Int) * 137438953472 = (477235487753 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS004G014082F03LogPositive.hi = q11EdgeS004G014082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G014082F03AtanMagnitude : Rat := ((457305063408295803689 : Rat) / 57657768850000000000)
def q11EdgeS004G014082F03AtanReduced : Rat := ((57657768850000000000 : Rat) / 457305063408295803689)
def q11EdgeS004G014082F03AtanRatio : Rat := ((-226673988008295803689 : Rat) / 1886878022483183214756)
def q11EdgeS004G014082F03AtanDown : Rat := ((-66043136483 : Rat) / 549755813888)
def q11EdgeS004G014082F03AtanUp : Rat := ((-132086272965 : Rat) / 1099511627776)
def q11EdgeS004G014082F03AtanIndex : Nat := 1
theorem q11EdgeS004G014082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G014082F03AtanArgument = q11EdgeS004G014082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G014082F03AtanArgument = N3.frac (457305063408295803689) (57657768850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (57657768850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57657768849999999999 rfl
  have hInt5 : (0 : Int) * 57657768850000000000 ≤ (457305063408295803689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 457305063408295803689 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G014082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G014082F03AtanMagnitude = N3.frac (457305063408295803689) (57657768850000000000) := rfl
  have hInt8 : (57657768850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57657768850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (457305063408295803689 : Int) * 57657768850000000000 = (457305063408295803689 : Int) * 57657768850000000000 := rfl
  have hBridge11 : q11EdgeS004G014082F03AtanArgument = q11EdgeS004G014082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G014082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G014082F03AtanMagnitude = q11EdgeS004G014082F03AtanReduced := by
  have hBridge1 : q11EdgeS004G014082F03AtanMagnitude = N3.frac (457305063408295803689) (57657768850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (57657768850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57657768849999999999 rfl
  have hInt5 : (1 : Int) * 57657768850000000000 < (457305063408295803689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399647294558295803688 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G014082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (57657768850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (457305063408295803689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (457305063408295803689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 57657768850000000000 * (457305063408295803689 : Int) = (57657768850000000000 : Int) * 1 * (457305063408295803689 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G014082F03AtanMagnitude) = N3.frac (57657768850000000000) (457305063408295803689) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G014082F03AtanReduced = N3.frac (57657768850000000000) (457305063408295803689) := rfl
  have hInt14 : (457305063408295803689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (457305063408295803689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (57657768850000000000 : Int) * 457305063408295803689 = (57657768850000000000 : Int) * 457305063408295803689 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G014082F03AtanMagnitude) = q11EdgeS004G014082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G014082F03AtanIndex_exact : atIdx q11EdgeS004G014082F03AtanReduced = q11EdgeS004G014082F03AtanIndex := by
  have hBridge1 : q11EdgeS004G014082F03AtanReduced = N3.frac (57657768850000000000) (457305063408295803689) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (457305063408295803689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 457305063408295803688 rfl
  have hInt12 : (1 : Int) * 457305063408295803689 ≤ (57657768850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3957087391704196311 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G014082F03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (457305063408295803689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 457305063408295803688 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (57657768850000000000 : Int) * 8 < (3 : Int) * 457305063408295803689 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 910653039424887411066 rfl
  have hBridge25 : q11EdgeS004G014082F03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G014082F03AtanIndex]
theorem q11EdgeS004G014082F03AtanRatio_exact : (q11EdgeS004G014082F03AtanReduced - (q11EdgeS004G014082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G014082F03AtanReduced * ((q11EdgeS004G014082F03AtanIndex : Rat) / 4)) = q11EdgeS004G014082F03AtanRatio := by
  have hBridge1 : q11EdgeS004G014082F03AtanReduced = N3.frac (57657768850000000000) (457305063408295803689) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G014082F03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G014082F03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G014082F03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G014082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (457305063408295803689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1829220253633183214756 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((57657768850000000000 : Int) * 4 - (1 : Int) * 457305063408295803689) * (1829220253633183214756 : Int) = (-226673988008295803689 : Int) * 457305063408295803689 * 4 := rfl
  have hBridge16 : (q11EdgeS004G014082F03AtanReduced - ((q11EdgeS004G014082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-226673988008295803689) (1829220253633183214756) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (457305063408295803689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (457305063408295803689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57657768850000000000 : Int) * (1 : Int) * (457305063408295803689 : Int) = (14414442212500000000 : Int) * 457305063408295803689 * 4 := rfl
  have hBridge22 : (q11EdgeS004G014082F03AtanReduced * ((q11EdgeS004G014082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (14414442212500000000) (457305063408295803689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (457305063408295803689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (457305063408295803689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 457305063408295803689 + (14414442212500000000 : Int) * 1) * (457305063408295803689 : Int) = (471719505620795803689 : Int) * 1 * 457305063408295803689 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G014082F03AtanReduced * ((q11EdgeS004G014082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (471719505620795803689) (457305063408295803689) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1829220253633183214756 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (457305063408295803689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1886878022483183214756 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (471719505620795803689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-226673988008295803689 : Int) * 457305063408295803689 * (1886878022483183214756 : Int) = (-226673988008295803689 : Int) * 1829220253633183214756 * (471719505620795803689 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G014082F03AtanReduced - ((q11EdgeS004G014082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G014082F03AtanReduced * ((q11EdgeS004G014082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-226673988008295803689) (1886878022483183214756) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G014082F03AtanRatio = N3.frac (-226673988008295803689) (1886878022483183214756) := rfl
  have hInt35 : (1886878022483183214756 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1886878022483183214756 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-226673988008295803689 : Int) * 1886878022483183214756 = (-226673988008295803689 : Int) * 1886878022483183214756 := rfl
  have hBridge38 : ((q11EdgeS004G014082F03AtanReduced - ((q11EdgeS004G014082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G014082F03AtanReduced * ((q11EdgeS004G014082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G014082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G014082F03AtanDown_exact : rdn q11EdgeS004G014082F03AtanRatio = q11EdgeS004G014082F03AtanDown := by
  have hBridge1 : q11EdgeS004G014082F03AtanRatio = N3.frac (-226673988008295803689) (1886878022483183214756) := rfl
  have hInt2 : 0 < (1886878022483183214756 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-132086272966 : Int) * 1886878022483183214756 ≤ (-226673988008295803689 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1781199943047879420632 rfl
  have hInt4 : (-226673988008295803689 : Int) * 1099511627776 < ((-132086272966 : Int)+1) * 1886878022483183214756 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105678079435303794123 rfl
  have hBridge5 : (rdn q11EdgeS004G014082F03AtanRatio) = N3.frac (-132086272966) 1099511627776 := root129_rdn_cert (-132086272966 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G014082F03AtanDown = N3.frac (-66043136483) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-132086272966 : Int) * 549755813888 = (-66043136483 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G014082F03AtanRatio) = q11EdgeS004G014082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G014082F03AtanUp_exact : rup q11EdgeS004G014082F03AtanRatio = q11EdgeS004G014082F03AtanUp := by
  have hBridge1 : q11EdgeS004G014082F03AtanRatio = N3.frac (-226673988008295803689) (1886878022483183214756) := rfl
  have hInt2 : 0 < (1886878022483183214756 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-132086272965 : Int)-1) * 1886878022483183214756 < (-226673988008295803689 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1781199943047879420631 rfl
  have hInt4 : (-226673988008295803689 : Int) * 1099511627776 ≤ (-132086272965 : Int) * 1886878022483183214756 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 105678079435303794124 rfl
  have hBridge5 : (rup q11EdgeS004G014082F03AtanRatio) = N3.frac (-132086272965) 1099511627776 := root129_rup_cert (-132086272965 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G014082F03AtanUp = N3.frac (-132086272965) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-132086272965 : Int) * 1099511627776 = (-132086272965 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G014082F03AtanRatio) = q11EdgeS004G014082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G014082F03AtanH0 : Rat := ((8696115607300590504721672425509562159046963318925892579490155903315746951356480134363077107843378164039759026089329079117 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G014082F03AtanH1 : Rat := ((9554377011075171548726607540541847183210639961806972111503347384894096621695313502678690673500187 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G014082F03AtanH2 : Rat := ((18936613414727520752900981564902176161503781257190473247954256727319343037 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G014082F03AtanH3 : Rat := ((8942735307436242649254576574006729488317195071855 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G014082F03AtanH4 : Rat := ((3285290741051620739958383 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G014082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G014082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G014082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G014082F03AtanP1 : Rat := ((4361695876512165609289 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G014082F03AtanP2 : Rat := ((19024390919183228627992030795666372603085521 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G014082F03AtanP3 : Rat := ((82978607425356976361553575930808742027856421006039188824339004569 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G014082F03AtanP4 : Rat := ((361927449845901290653978412477003209018868613289385606264673684147381363311769639841441 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G014082F03AtanP5 : Rat := ((1578617465589431287817275008381118176514502545018109056641183674140373121394311256772834472051519719116745449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G014082F03AtanP6 : Rat := ((6885449290251507933355845512657723164339133777194653463984042219789874137003078611559165371621320913645996226184894397809802875761 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G014082F03AtanH6_exact : hsum (-q11EdgeS004G014082F03AtanDown ^ 2) 6 0 = q11EdgeS004G014082F03AtanH6 := by
  have hBridge1 : q11EdgeS004G014082F03AtanDown = N3.frac (-66043136483) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-66043136483 : Int) * (-66043136483 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4361695876512165609289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G014082F03AtanDown * q11EdgeS004G014082F03AtanDown) = N3.frac (4361695876512165609289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F03AtanDown ^ 2) = (q11EdgeS004G014082F03AtanDown * q11EdgeS004G014082F03AtanDown) := pow_two q11EdgeS004G014082F03AtanDown
  have hBridge8 : (q11EdgeS004G014082F03AtanDown ^ 2) = N3.frac (4361695876512165609289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082F03AtanDown ^ 2)) = N3.frac (-4361695876512165609289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4361695876512165609289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G014082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G014082F03AtanH5_exact : hsum (-q11EdgeS004G014082F03AtanDown ^ 2) 5 1 = q11EdgeS004G014082F03AtanH5 := by
  have hBridge1 : q11EdgeS004G014082F03AtanDown = N3.frac (-66043136483) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-66043136483 : Int) * (-66043136483 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4361695876512165609289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G014082F03AtanDown * q11EdgeS004G014082F03AtanDown) = N3.frac (4361695876512165609289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F03AtanDown ^ 2) = (q11EdgeS004G014082F03AtanDown * q11EdgeS004G014082F03AtanDown) := pow_two q11EdgeS004G014082F03AtanDown
  have hBridge8 : (q11EdgeS004G014082F03AtanDown ^ 2) = N3.frac (4361695876512165609289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082F03AtanDown ^ 2)) = N3.frac (-4361695876512165609289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4361695876512165609289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4361695876512165609289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G014082F03AtanDown ^ 2)) * q11EdgeS004G014082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G014082F03AtanDown ^ 2)) * q11EdgeS004G014082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G014082F03AtanDown ^ 2)) * q11EdgeS004G014082F03AtanH6)) = q11EdgeS004G014082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082F03AtanDown ^ 2) 5 0 q11EdgeS004G014082F03AtanH6 q11EdgeS004G014082F03AtanH5 q11EdgeS004G014082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e94872257831eac3 : q11EdgeS004G014082F03AtanH4 = N3.frac (3285290741051620739958383) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G014082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F03AtanH4_exact : hsum (-q11EdgeS004G014082F03AtanDown ^ 2) 4 2 = q11EdgeS004G014082F03AtanH4 := by
  have hBridge1 : q11EdgeS004G014082F03AtanDown = N3.frac (-66043136483) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-66043136483 : Int) * (-66043136483 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4361695876512165609289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G014082F03AtanDown * q11EdgeS004G014082F03AtanDown) = N3.frac (4361695876512165609289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F03AtanDown ^ 2) = (q11EdgeS004G014082F03AtanDown * q11EdgeS004G014082F03AtanDown) := pow_two q11EdgeS004G014082F03AtanDown
  have hBridge8 : (q11EdgeS004G014082F03AtanDown ^ 2) = N3.frac (4361695876512165609289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082F03AtanDown ^ 2)) = N3.frac (-4361695876512165609289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4361695876512165609289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082F03AtanH4 = N3.frac (3285290741051620739958383) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e94872257831eac3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4361695876512165609289 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-4361695876512165609289 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G014082F03AtanDown ^ 2)) * q11EdgeS004G014082F03AtanH5) = N3.frac (-4361695876512165609289) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-4361695876512165609289 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3285290741051620739958383 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G014082F03AtanDown ^ 2)) * q11EdgeS004G014082F03AtanH5)) = N3.frac (3285290741051620739958383) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3285290741051620739958383 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3285290741051620739958383 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G014082F03AtanDown ^ 2)) * q11EdgeS004G014082F03AtanH5)) = q11EdgeS004G014082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082F03AtanDown ^ 2) 4 1 q11EdgeS004G014082F03AtanH5 q11EdgeS004G014082F03AtanH4 q11EdgeS004G014082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_da500fd0dd494974 : q11EdgeS004G014082F03AtanH3 = N3.frac (8942735307436242649254576574006729488317195071855) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G014082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F03AtanH3_exact : hsum (-q11EdgeS004G014082F03AtanDown ^ 2) 3 3 = q11EdgeS004G014082F03AtanH3 := by
  have hBridge1 : q11EdgeS004G014082F03AtanDown = N3.frac (-66043136483) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-66043136483 : Int) * (-66043136483 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4361695876512165609289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G014082F03AtanDown * q11EdgeS004G014082F03AtanDown) = N3.frac (4361695876512165609289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F03AtanDown ^ 2) = (q11EdgeS004G014082F03AtanDown * q11EdgeS004G014082F03AtanDown) := pow_two q11EdgeS004G014082F03AtanDown
  have hBridge8 : (q11EdgeS004G014082F03AtanDown ^ 2) = N3.frac (4361695876512165609289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082F03AtanDown ^ 2)) = N3.frac (-4361695876512165609289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4361695876512165609289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082F03AtanH3 = N3.frac (8942735307436242649254576574006729488317195071855) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_da500fd0dd494974
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082F03AtanH4 = N3.frac (3285290741051620739958383) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e94872257831eac3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4361695876512165609289 : Int) * (3285290741051620739958383 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-14329439078388451018674761203610242257698219687 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082F03AtanDown ^ 2)) * q11EdgeS004G014082F03AtanH4) = N3.frac (-14329439078388451018674761203610242257698219687) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-14329439078388451018674761203610242257698219687 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8942735307436242649254576574006729488317195071855 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G014082F03AtanDown ^ 2)) * q11EdgeS004G014082F03AtanH4)) = N3.frac (8942735307436242649254576574006729488317195071855) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8942735307436242649254576574006729488317195071855 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8942735307436242649254576574006729488317195071855 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G014082F03AtanDown ^ 2)) * q11EdgeS004G014082F03AtanH4)) = q11EdgeS004G014082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082F03AtanDown ^ 2) 3 2 q11EdgeS004G014082F03AtanH4 q11EdgeS004G014082F03AtanH3 q11EdgeS004G014082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6eaf0b16f6678772 : q11EdgeS004G014082F03AtanH2 = N3.frac (18936613414727520752900981564902176161503781257190473247954256727319343037) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G014082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F03AtanH2_exact : hsum (-q11EdgeS004G014082F03AtanDown ^ 2) 2 4 = q11EdgeS004G014082F03AtanH2 := by
  have hBridge1 : q11EdgeS004G014082F03AtanDown = N3.frac (-66043136483) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-66043136483 : Int) * (-66043136483 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4361695876512165609289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G014082F03AtanDown * q11EdgeS004G014082F03AtanDown) = N3.frac (4361695876512165609289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F03AtanDown ^ 2) = (q11EdgeS004G014082F03AtanDown * q11EdgeS004G014082F03AtanDown) := pow_two q11EdgeS004G014082F03AtanDown
  have hBridge8 : (q11EdgeS004G014082F03AtanDown ^ 2) = N3.frac (4361695876512165609289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082F03AtanDown ^ 2)) = N3.frac (-4361695876512165609289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4361695876512165609289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082F03AtanH2 = N3.frac (18936613414727520752900981564902176161503781257190473247954256727319343037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6eaf0b16f6678772
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082F03AtanH3 = N3.frac (8942735307436242649254576574006729488317195071855) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_da500fd0dd494974
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4361695876512165609289 : Int) * (8942735307436242649254576574006729488317195071855 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-39005491715184413173632337065947678538138562733167656591252084210461095 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082F03AtanDown ^ 2)) * q11EdgeS004G014082F03AtanH3) = N3.frac (-39005491715184413173632337065947678538138562733167656591252084210461095) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-39005491715184413173632337065947678538138562733167656591252084210461095 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (18936613414727520752900981564902176161503781257190473247954256727319343037 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G014082F03AtanDown ^ 2)) * q11EdgeS004G014082F03AtanH3)) = N3.frac (18936613414727520752900981564902176161503781257190473247954256727319343037) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (18936613414727520752900981564902176161503781257190473247954256727319343037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (18936613414727520752900981564902176161503781257190473247954256727319343037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G014082F03AtanDown ^ 2)) * q11EdgeS004G014082F03AtanH3)) = q11EdgeS004G014082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082F03AtanDown ^ 2) 2 3 q11EdgeS004G014082F03AtanH3 q11EdgeS004G014082F03AtanH2 q11EdgeS004G014082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_25e9bd9f7b992d08 : q11EdgeS004G014082F03AtanH1 = N3.frac (9554377011075171548726607540541847183210639961806972111503347384894096621695313502678690673500187) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G014082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F03AtanH1_exact : hsum (-q11EdgeS004G014082F03AtanDown ^ 2) 1 5 = q11EdgeS004G014082F03AtanH1 := by
  have hBridge1 : q11EdgeS004G014082F03AtanDown = N3.frac (-66043136483) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-66043136483 : Int) * (-66043136483 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4361695876512165609289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G014082F03AtanDown * q11EdgeS004G014082F03AtanDown) = N3.frac (4361695876512165609289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F03AtanDown ^ 2) = (q11EdgeS004G014082F03AtanDown * q11EdgeS004G014082F03AtanDown) := pow_two q11EdgeS004G014082F03AtanDown
  have hBridge8 : (q11EdgeS004G014082F03AtanDown ^ 2) = N3.frac (4361695876512165609289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082F03AtanDown ^ 2)) = N3.frac (-4361695876512165609289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4361695876512165609289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082F03AtanH1 = N3.frac (9554377011075171548726607540541847183210639961806972111503347384894096621695313502678690673500187) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_25e9bd9f7b992d08
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082F03AtanH2 = N3.frac (18936613414727520752900981564902176161503781257190473247954256727319343037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6eaf0b16f6678772
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4361695876512165609289 : Int) * (18936613414727520752900981564902176161503781257190473247954256727319343037 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-82595748646121987079056797840311771344530832419332377906156744147558781729060853870220304670693 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082F03AtanDown ^ 2)) * q11EdgeS004G014082F03AtanH2) = N3.frac (-82595748646121987079056797840311771344530832419332377906156744147558781729060853870220304670693) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-82595748646121987079056797840311771344530832419332377906156744147558781729060853870220304670693 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9554377011075171548726607540541847183210639961806972111503347384894096621695313502678690673500187 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G014082F03AtanDown ^ 2)) * q11EdgeS004G014082F03AtanH2)) = N3.frac (9554377011075171548726607540541847183210639961806972111503347384894096621695313502678690673500187) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9554377011075171548726607540541847183210639961806972111503347384894096621695313502678690673500187 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9554377011075171548726607540541847183210639961806972111503347384894096621695313502678690673500187 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G014082F03AtanDown ^ 2)) * q11EdgeS004G014082F03AtanH2)) = q11EdgeS004G014082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082F03AtanDown ^ 2) 1 4 q11EdgeS004G014082F03AtanH2 q11EdgeS004G014082F03AtanH1 q11EdgeS004G014082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_69262a1d406e6496 : q11EdgeS004G014082F03AtanH0 = N3.frac (8696115607300590504721672425509562159046963318925892579490155903315746951356480134363077107843378164039759026089329079117) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G014082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F03AtanH0_exact : hsum (-q11EdgeS004G014082F03AtanDown ^ 2) 0 6 = q11EdgeS004G014082F03AtanH0 := by
  have hBridge1 : q11EdgeS004G014082F03AtanDown = N3.frac (-66043136483) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-66043136483 : Int) * (-66043136483 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4361695876512165609289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G014082F03AtanDown * q11EdgeS004G014082F03AtanDown) = N3.frac (4361695876512165609289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F03AtanDown ^ 2) = (q11EdgeS004G014082F03AtanDown * q11EdgeS004G014082F03AtanDown) := pow_two q11EdgeS004G014082F03AtanDown
  have hBridge8 : (q11EdgeS004G014082F03AtanDown ^ 2) = N3.frac (4361695876512165609289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082F03AtanDown ^ 2)) = N3.frac (-4361695876512165609289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4361695876512165609289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082F03AtanH0 = N3.frac (8696115607300590504721672425509562159046963318925892579490155903315746951356480134363077107843378164039759026089329079117) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_69262a1d406e6496
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082F03AtanH1 = N3.frac (9554377011075171548726607540541847183210639961806972111503347384894096621695313502678690673500187) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_25e9bd9f7b992d08
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4361695876512165609289 : Int) * (9554377011075171548726607540541847183210639961806972111503347384894096621695313502678690673500187 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-41673286811849205393327507098285638367519661692524873594057642009784308690741290824150576839900728465518797041110437043 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082F03AtanDown ^ 2)) * q11EdgeS004G014082F03AtanH1) = N3.frac (-41673286811849205393327507098285638367519661692524873594057642009784308690741290824150576839900728465518797041110437043) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-41673286811849205393327507098285638367519661692524873594057642009784308690741290824150576839900728465518797041110437043 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8696115607300590504721672425509562159046963318925892579490155903315746951356480134363077107843378164039759026089329079117 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G014082F03AtanDown ^ 2)) * q11EdgeS004G014082F03AtanH1)) = N3.frac (8696115607300590504721672425509562159046963318925892579490155903315746951356480134363077107843378164039759026089329079117) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8696115607300590504721672425509562159046963318925892579490155903315746951356480134363077107843378164039759026089329079117 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8696115607300590504721672425509562159046963318925892579490155903315746951356480134363077107843378164039759026089329079117 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G014082F03AtanDown ^ 2)) * q11EdgeS004G014082F03AtanH1)) = q11EdgeS004G014082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082F03AtanDown ^ 2) 0 5 q11EdgeS004G014082F03AtanH1 q11EdgeS004G014082F03AtanH0 q11EdgeS004G014082F03AtanH1_exact hBridge33
theorem q11EdgeS004G014082F03AtanP0_exact : (q11EdgeS004G014082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G014082F03AtanP0 := by
  have hBridge1 : q11EdgeS004G014082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G014082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8af741694eb948a4 : q11EdgeS004G014082F03AtanP1 = N3.frac (4361695876512165609289) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G014082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F03AtanP1_exact : (q11EdgeS004G014082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G014082F03AtanP1 := by
  have hBridge1 : q11EdgeS004G014082F03AtanP1 = N3.frac (4361695876512165609289) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8af741694eb948a4
  have hBridge2 : q11EdgeS004G014082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G014082F03AtanDown = N3.frac (-66043136483) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-66043136483 : Int) * (-66043136483 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4361695876512165609289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G014082F03AtanDown * q11EdgeS004G014082F03AtanDown) = N3.frac (4361695876512165609289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082F03AtanDown ^ 2) = (q11EdgeS004G014082F03AtanDown * q11EdgeS004G014082F03AtanDown) := pow_two q11EdgeS004G014082F03AtanDown
  have hBridge10 : (q11EdgeS004G014082F03AtanDown ^ 2) = N3.frac (4361695876512165609289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4361695876512165609289 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4361695876512165609289 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082F03AtanP0 * (q11EdgeS004G014082F03AtanDown ^ 2)) = N3.frac (4361695876512165609289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4361695876512165609289 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (4361695876512165609289 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082F03AtanP0 * (q11EdgeS004G014082F03AtanDown ^ 2)) = q11EdgeS004G014082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082F03AtanDown ^ 2) 0 q11EdgeS004G014082F03AtanP0 q11EdgeS004G014082F03AtanP1 q11EdgeS004G014082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0af13bc66c9a16a2 : q11EdgeS004G014082F03AtanP2 = N3.frac (19024390919183228627992030795666372603085521) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G014082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F03AtanP2_exact : (q11EdgeS004G014082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G014082F03AtanP2 := by
  have hBridge1 : q11EdgeS004G014082F03AtanP2 = N3.frac (19024390919183228627992030795666372603085521) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0af13bc66c9a16a2
  have hBridge2 : q11EdgeS004G014082F03AtanP1 = N3.frac (4361695876512165609289) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8af741694eb948a4
  have hBridge3 : q11EdgeS004G014082F03AtanDown = N3.frac (-66043136483) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-66043136483 : Int) * (-66043136483 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4361695876512165609289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G014082F03AtanDown * q11EdgeS004G014082F03AtanDown) = N3.frac (4361695876512165609289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082F03AtanDown ^ 2) = (q11EdgeS004G014082F03AtanDown * q11EdgeS004G014082F03AtanDown) := pow_two q11EdgeS004G014082F03AtanDown
  have hBridge10 : (q11EdgeS004G014082F03AtanDown ^ 2) = N3.frac (4361695876512165609289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4361695876512165609289 : Int) * (4361695876512165609289 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (19024390919183228627992030795666372603085521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082F03AtanP1 * (q11EdgeS004G014082F03AtanDown ^ 2)) = N3.frac (19024390919183228627992030795666372603085521) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19024390919183228627992030795666372603085521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (19024390919183228627992030795666372603085521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082F03AtanP1 * (q11EdgeS004G014082F03AtanDown ^ 2)) = q11EdgeS004G014082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082F03AtanDown ^ 2) 1 q11EdgeS004G014082F03AtanP1 q11EdgeS004G014082F03AtanP2 q11EdgeS004G014082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3ce1e60a4b8e4c41 : q11EdgeS004G014082F03AtanP3 = N3.frac (82978607425356976361553575930808742027856421006039188824339004569) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G014082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F03AtanP3_exact : (q11EdgeS004G014082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G014082F03AtanP3 := by
  have hBridge1 : q11EdgeS004G014082F03AtanP3 = N3.frac (82978607425356976361553575930808742027856421006039188824339004569) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3ce1e60a4b8e4c41
  have hBridge2 : q11EdgeS004G014082F03AtanP2 = N3.frac (19024390919183228627992030795666372603085521) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0af13bc66c9a16a2
  have hBridge3 : q11EdgeS004G014082F03AtanDown = N3.frac (-66043136483) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-66043136483 : Int) * (-66043136483 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4361695876512165609289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G014082F03AtanDown * q11EdgeS004G014082F03AtanDown) = N3.frac (4361695876512165609289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082F03AtanDown ^ 2) = (q11EdgeS004G014082F03AtanDown * q11EdgeS004G014082F03AtanDown) := pow_two q11EdgeS004G014082F03AtanDown
  have hBridge10 : (q11EdgeS004G014082F03AtanDown ^ 2) = N3.frac (4361695876512165609289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19024390919183228627992030795666372603085521 : Int) * (4361695876512165609289 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (82978607425356976361553575930808742027856421006039188824339004569 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082F03AtanP2 * (q11EdgeS004G014082F03AtanDown ^ 2)) = N3.frac (82978607425356976361553575930808742027856421006039188824339004569) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (82978607425356976361553575930808742027856421006039188824339004569 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (82978607425356976361553575930808742027856421006039188824339004569 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082F03AtanP2 * (q11EdgeS004G014082F03AtanDown ^ 2)) = q11EdgeS004G014082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082F03AtanDown ^ 2) 2 q11EdgeS004G014082F03AtanP2 q11EdgeS004G014082F03AtanP3 q11EdgeS004G014082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3f5a7e1180b1cdde : q11EdgeS004G014082F03AtanP4 = N3.frac (361927449845901290653978412477003209018868613289385606264673684147381363311769639841441) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G014082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F03AtanP4_exact : (q11EdgeS004G014082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G014082F03AtanP4 := by
  have hBridge1 : q11EdgeS004G014082F03AtanP4 = N3.frac (361927449845901290653978412477003209018868613289385606264673684147381363311769639841441) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3f5a7e1180b1cdde
  have hBridge2 : q11EdgeS004G014082F03AtanP3 = N3.frac (82978607425356976361553575930808742027856421006039188824339004569) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3ce1e60a4b8e4c41
  have hBridge3 : q11EdgeS004G014082F03AtanDown = N3.frac (-66043136483) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-66043136483 : Int) * (-66043136483 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4361695876512165609289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G014082F03AtanDown * q11EdgeS004G014082F03AtanDown) = N3.frac (4361695876512165609289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082F03AtanDown ^ 2) = (q11EdgeS004G014082F03AtanDown * q11EdgeS004G014082F03AtanDown) := pow_two q11EdgeS004G014082F03AtanDown
  have hBridge10 : (q11EdgeS004G014082F03AtanDown ^ 2) = N3.frac (4361695876512165609289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (82978607425356976361553575930808742027856421006039188824339004569 : Int) * (4361695876512165609289 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (361927449845901290653978412477003209018868613289385606264673684147381363311769639841441 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082F03AtanP3 * (q11EdgeS004G014082F03AtanDown ^ 2)) = N3.frac (361927449845901290653978412477003209018868613289385606264673684147381363311769639841441) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (361927449845901290653978412477003209018868613289385606264673684147381363311769639841441 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (361927449845901290653978412477003209018868613289385606264673684147381363311769639841441 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082F03AtanP3 * (q11EdgeS004G014082F03AtanDown ^ 2)) = q11EdgeS004G014082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082F03AtanDown ^ 2) 3 q11EdgeS004G014082F03AtanP3 q11EdgeS004G014082F03AtanP4 q11EdgeS004G014082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d899ab9daa7e4666 : q11EdgeS004G014082F03AtanP5 = N3.frac (1578617465589431287817275008381118176514502545018109056641183674140373121394311256772834472051519719116745449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G014082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F03AtanP5_exact : (q11EdgeS004G014082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G014082F03AtanP5 := by
  have hBridge1 : q11EdgeS004G014082F03AtanP5 = N3.frac (1578617465589431287817275008381118176514502545018109056641183674140373121394311256772834472051519719116745449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d899ab9daa7e4666
  have hBridge2 : q11EdgeS004G014082F03AtanP4 = N3.frac (361927449845901290653978412477003209018868613289385606264673684147381363311769639841441) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3f5a7e1180b1cdde
  have hBridge3 : q11EdgeS004G014082F03AtanDown = N3.frac (-66043136483) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-66043136483 : Int) * (-66043136483 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4361695876512165609289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G014082F03AtanDown * q11EdgeS004G014082F03AtanDown) = N3.frac (4361695876512165609289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082F03AtanDown ^ 2) = (q11EdgeS004G014082F03AtanDown * q11EdgeS004G014082F03AtanDown) := pow_two q11EdgeS004G014082F03AtanDown
  have hBridge10 : (q11EdgeS004G014082F03AtanDown ^ 2) = N3.frac (4361695876512165609289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (361927449845901290653978412477003209018868613289385606264673684147381363311769639841441 : Int) * (4361695876512165609289 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1578617465589431287817275008381118176514502545018109056641183674140373121394311256772834472051519719116745449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082F03AtanP4 * (q11EdgeS004G014082F03AtanDown ^ 2)) = N3.frac (1578617465589431287817275008381118176514502545018109056641183674140373121394311256772834472051519719116745449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1578617465589431287817275008381118176514502545018109056641183674140373121394311256772834472051519719116745449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1578617465589431287817275008381118176514502545018109056641183674140373121394311256772834472051519719116745449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082F03AtanP4 * (q11EdgeS004G014082F03AtanDown ^ 2)) = q11EdgeS004G014082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082F03AtanDown ^ 2) 4 q11EdgeS004G014082F03AtanP4 q11EdgeS004G014082F03AtanP5 q11EdgeS004G014082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_075f0a71df1d34e5 : q11EdgeS004G014082F03AtanP6 = N3.frac (6885449290251507933355845512657723164339133777194653463984042219789874137003078611559165371621320913645996226184894397809802875761) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G014082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F03AtanP6_exact : (q11EdgeS004G014082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G014082F03AtanP6 := by
  have hBridge1 : q11EdgeS004G014082F03AtanP6 = N3.frac (6885449290251507933355845512657723164339133777194653463984042219789874137003078611559165371621320913645996226184894397809802875761) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_075f0a71df1d34e5
  have hBridge2 : q11EdgeS004G014082F03AtanP5 = N3.frac (1578617465589431287817275008381118176514502545018109056641183674140373121394311256772834472051519719116745449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d899ab9daa7e4666
  have hBridge3 : q11EdgeS004G014082F03AtanDown = N3.frac (-66043136483) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-66043136483 : Int) * (-66043136483 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4361695876512165609289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G014082F03AtanDown * q11EdgeS004G014082F03AtanDown) = N3.frac (4361695876512165609289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082F03AtanDown ^ 2) = (q11EdgeS004G014082F03AtanDown * q11EdgeS004G014082F03AtanDown) := pow_two q11EdgeS004G014082F03AtanDown
  have hBridge10 : (q11EdgeS004G014082F03AtanDown ^ 2) = N3.frac (4361695876512165609289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1578617465589431287817275008381118176514502545018109056641183674140373121394311256772834472051519719116745449 : Int) * (4361695876512165609289 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (6885449290251507933355845512657723164339133777194653463984042219789874137003078611559165371621320913645996226184894397809802875761 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082F03AtanP5 * (q11EdgeS004G014082F03AtanDown ^ 2)) = N3.frac (6885449290251507933355845512657723164339133777194653463984042219789874137003078611559165371621320913645996226184894397809802875761) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6885449290251507933355845512657723164339133777194653463984042219789874137003078611559165371621320913645996226184894397809802875761 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (6885449290251507933355845512657723164339133777194653463984042219789874137003078611559165371621320913645996226184894397809802875761 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082F03AtanP5 * (q11EdgeS004G014082F03AtanDown ^ 2)) = q11EdgeS004G014082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082F03AtanDown ^ 2) 5 q11EdgeS004G014082F03AtanP5 q11EdgeS004G014082F03AtanP6 q11EdgeS004G014082F03AtanP5_exact hBridge19
def q11EdgeS004G014082F03AtanSeries : QI := ⟨((-2256503487788852215664268407848376300873055731862389226613777419825600133512506636446449958789669429277019653946241140673938738377789459785507121844937152587 : Rat) / (45045 * 2 ^ 507)), ((-2256503487768535465334707978190891772474229469421111409299980246500349925016814694689467599149835164879291859516454793518068055719350416796489918934745229237 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G014082F03AtanShifted : QI := ⟨((225746349679865622764894489243179702324862724598832387832496673095124660222062106974759645723678783199754347603775926313111061289576844984866410388399064930469912263845797 : Rat) / (4295825958251953125 * 2 ^ 507)), ((225746349681803179066708339543038849043433506277417365315251039532277211012554575411383246534278176769782206448995000320349380254934595352895185783639460636427546138974299 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G014082F03AtanPositive : QI := ⟨((2601569687727925450080382557413186548530960147767007263333159889016626250191632638041815721690805728440993773287071051243399303272864732699729786381718808912337702851766181 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2601569687729863006391196034173780662933536308467418364095430774067304793013513952894204114179813847921954060190689804984454864101413763792771390837085511230239134549481563 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G014082F03AtanValue : QI := ⟨((1589208249145 : Rat) / 1099511627776), ((397302062287 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_9ea391b521c22857 : q11EdgeS004G014082F03AtanSeries.lo = N3.frac (-2256503487788852215664268407848376300873055731862389226613777419825600133512506636446449958789669429277019653946241140673938738377789459785507121844937152587) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G014082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_913d392875c9d3a0 : q11EdgeS004G014082F03AtanSeries.hi = N3.frac (-2256503487768535465334707978190891772474229469421111409299980246500349925016814694689467599149835164879291859516454793518068055719350416796489918934745229237) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G014082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F03AtanSeries_exact : atser q11EdgeS004G014082F03AtanRatio = q11EdgeS004G014082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G014082F03AtanRatio q11EdgeS004G014082F03AtanDown q11EdgeS004G014082F03AtanUp q11EdgeS004G014082F03AtanH0 q11EdgeS004G014082F03AtanP6 q11EdgeS004G014082F03AtanSeries
    q11EdgeS004G014082F03AtanDown_exact q11EdgeS004G014082F03AtanUp_exact q11EdgeS004G014082F03AtanH0_exact q11EdgeS004G014082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082F03AtanDown = N3.frac (-66043136483) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G014082F03AtanUp = N3.frac (-132086272965) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G014082F03AtanH0 = N3.frac (8696115607300590504721672425509562159046963318925892579490155903315746951356480134363077107843378164039759026089329079117) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_69262a1d406e6496
  have hBridge7 : q11EdgeS004G014082F03AtanP6 = N3.frac (6885449290251507933355845512657723164339133777194653463984042219789874137003078611559165371621320913645996226184894397809802875761) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_075f0a71df1d34e5
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-66043136483 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66043136482 rfl
  have hBridge11 : q11EdgeS004G014082F03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-66043136483 : Int) * (8696115607300590504721672425509562159046963318925892579490155903315746951356480134363077107843378164039759026089329079117 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-574318749924899329909827267925945664491510751678517380589865292877630028151527179500218879709153133875459767998448718122024736125511 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G014082F03AtanDown * q11EdgeS004G014082F03AtanH0) = N3.frac (-574318749924899329909827267925945664491510751678517380589865292877630028151527179500218879709153133875459767998448718122024736125511) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G014082F03AtanDown) = N3.frac (66043136483) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-66043136483) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (66043136483 : Int) * (6885449290251507933355845512657723164339133777194653463984042219789874137003078611559165371621320913645996226184894397809802875761 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (454736667222855819839177373398317115006480050545261811579786825255616941211486161334380100067554312092664785912431919107494907599209615488563 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G014082F03AtanDown) * q11EdgeS004G014082F03AtanP6) = N3.frac (454736667222855819839177373398317115006480050545261811579786825255616941211486161334380100067554312092664785912431919107494907599209615488563) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (454736667222855819839177373398317115006480050545261811579786825255616941211486161334380100067554312092664785912431919107494907599209615488563 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (454736667222855819839177373398317115006480050545261811579786825255616941211486161334380100067554312092664785912431919107494907599209615488563 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G014082F03AtanDown) * q11EdgeS004G014082F03AtanP6) / (13 : Rat)) = N3.frac (454736667222855819839177373398317115006480050545261811579786825255616941211486161334380100067554312092664785912431919107494907599209615488563) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-574318749924899329909827267925945664491510751678517380589865292877630028151527179500218879709153133875459767998448718122024736125511 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (454736667222855819839177373398317115006480050545261811579786825255616941211486161334380100067554312092664785912431919107494907599209615488563 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-2256503487788852215664268407848376300873055731862389226613777419825600133512506636446449958789669429277019653946241140673938738377789459785507121844937152587 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G014082F03AtanDown * q11EdgeS004G014082F03AtanH0) - (((-q11EdgeS004G014082F03AtanDown) * q11EdgeS004G014082F03AtanP6) / (13 : Rat))) = N3.frac (-2256503487788852215664268407848376300873055731862389226613777419825600133512506636446449958789669429277019653946241140673938738377789459785507121844937152587) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-574318749924899329909827267925945664491510751678517380589865292877630028151527179500218879709153133875459767998448718122024736125511 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (454736667222855819839177373398317115006480050545261811579786825255616941211486161334380100067554312092664785912431919107494907599209615488563 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-2256503487785700890560414017016890801675405394255394319863498755471352210813485211043854359691622175183551502563438973707565585178374520075844599209601410997 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G014082F03AtanDown * q11EdgeS004G014082F03AtanH0) + (((-q11EdgeS004G014082F03AtanDown) * q11EdgeS004G014082F03AtanP6) / (13 : Rat))) = N3.frac (-2256503487785700890560414017016890801675405394255394319863498755471352210813485211043854359691622175183551502563438973707565585178374520075844599209601410997) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-132086272965 : Int) * 549755813888 - (-66043136483 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G014082F03AtanUp - q11EdgeS004G014082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-2256503487785700890560414017016890801675405394255394319863498755471352210813485211043854359691622175183551502563438973707565585178374520075844599209601410997 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-2256503487768535465334707978190891772474229469421111409299980246500349925016814694689467599149835164879291859516454793518068055719350416796489918934745229237 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G014082F03AtanDown * q11EdgeS004G014082F03AtanH0) + (((-q11EdgeS004G014082F03AtanDown) * q11EdgeS004G014082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G014082F03AtanUp - q11EdgeS004G014082F03AtanDown)) = N3.frac (-2256503487768535465334707978190891772474229469421111409299980246500349925016814694689467599149835164879291859516454793518068055719350416796489918934745229237) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G014082F03AtanSeries.lo = N3.frac (-2256503487788852215664268407848376300873055731862389226613777419825600133512506636446449958789669429277019653946241140673938738377789459785507121844937152587) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9ea391b521c22857
  have hBridge53 : q11EdgeS004G014082F03AtanSeries.hi = N3.frac (-2256503487768535465334707978190891772474229469421111409299980246500349925016814694689467599149835164879291859516454793518068055719350416796489918934745229237) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_913d392875c9d3a0
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-2256503487788852215664268407848376300873055731862389226613777419825600133512506636446449958789669429277019653946241140673938738377789459785507121844937152587 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-2256503487788852215664268407848376300873055731862389226613777419825600133512506636446449958789669429277019653946241140673938738377789459785507121844937152587 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G014082F03AtanDown * q11EdgeS004G014082F03AtanH0) - (((-q11EdgeS004G014082F03AtanDown) * q11EdgeS004G014082F03AtanP6) / (13 : Rat))) = q11EdgeS004G014082F03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-2256503487768535465334707978190891772474229469421111409299980246500349925016814694689467599149835164879291859516454793518068055719350416796489918934745229237 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-2256503487768535465334707978190891772474229469421111409299980246500349925016814694689467599149835164879291859516454793518068055719350416796489918934745229237 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G014082F03AtanDown * q11EdgeS004G014082F03AtanH0) + (((-q11EdgeS004G014082F03AtanDown) * q11EdgeS004G014082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G014082F03AtanUp - q11EdgeS004G014082F03AtanDown)) = q11EdgeS004G014082F03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_f893cbb5c40406f7 : q11EdgeS004G014082F03AtanShifted.lo = N3.frac (225746349679865622764894489243179702324862724598832387832496673095124660222062106974759645723678783199754347603775926313111061289576844984866410388399064930469912263845797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G014082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a5e2055de2405c78 : q11EdgeS004G014082F03AtanShifted.hi = N3.frac (225746349681803179066708339543038849043433506277417365315251039532277211012554575411383246534278176769782206448995000320349380254934595352895185783639460636427546138974299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G014082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F03AtanShifted_exact : atanS q11EdgeS004G014082F03AtanReduced = q11EdgeS004G014082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G014082F03AtanReduced q11EdgeS004G014082F03AtanRatio q11EdgeS004G014082F03AtanIndex q11EdgeS004G014082F03AtanSeries q11EdgeS004G014082F03AtanShifted
    q11EdgeS004G014082F03AtanIndex_exact q11EdgeS004G014082F03AtanRatio_exact q11EdgeS004G014082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G014082F03AtanSeries.lo = N3.frac (-2256503487788852215664268407848376300873055731862389226613777419825600133512506636446449958789669429277019653946241140673938738377789459785507121844937152587) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9ea391b521c22857
  have hBridge9 : q11EdgeS004G014082F03AtanSeries.hi = N3.frac (-2256503487768535465334707978190891772474229469421111409299980246500349925016814694689467599149835164879291859516454793518068055719350416796489918934745229237) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_913d392875c9d3a0
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-2256503487788852215664268407848376300873055731862389226613777419825600133512506636446449958789669429277019653946241140673938738377789459785507121844937152587 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (225746349679865622764894489243179702324862724598832387832496673095124660222062106974759645723678783199754347603775926313111061289576844984866410388399064930469912263845797 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G014082F03AtanSeries.lo) = N3.frac (225746349679865622764894489243179702324862724598832387832496673095124660222062106974759645723678783199754347603775926313111061289576844984866410388399064930469912263845797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-2256503487768535465334707978190891772474229469421111409299980246500349925016814694689467599149835164879291859516454793518068055719350416796489918934745229237 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (225746349681803179066708339543038849043433506277417365315251039532277211012554575411383246534278176769782206448995000320349380254934595352895185783639460636427546138974299 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G014082F03AtanSeries.hi) = N3.frac (225746349681803179066708339543038849043433506277417365315251039532277211012554575411383246534278176769782206448995000320349380254934595352895185783639460636427546138974299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G014082F03AtanShifted.lo = N3.frac (225746349679865622764894489243179702324862724598832387832496673095124660222062106974759645723678783199754347603775926313111061289576844984866410388399064930469912263845797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f893cbb5c40406f7
  have hBridge21 : q11EdgeS004G014082F03AtanShifted.hi = N3.frac (225746349681803179066708339543038849043433506277417365315251039532277211012554575411383246534278176769782206448995000320349380254934595352895185783639460636427546138974299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a5e2055de2405c78
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (225746349679865622764894489243179702324862724598832387832496673095124660222062106974759645723678783199754347603775926313111061289576844984866410388399064930469912263845797 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (225746349679865622764894489243179702324862724598832387832496673095124660222062106974759645723678783199754347603775926313111061289576844984866410388399064930469912263845797 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G014082F03AtanSeries.lo) = q11EdgeS004G014082F03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (225746349681803179066708339543038849043433506277417365315251039532277211012554575411383246534278176769782206448995000320349380254934595352895185783639460636427546138974299 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (225746349681803179066708339543038849043433506277417365315251039532277211012554575411383246534278176769782206448995000320349380254934595352895185783639460636427546138974299 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G014082F03AtanSeries.hi) = q11EdgeS004G014082F03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G014082F03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_bcc655ee3c8ee868 : q11EdgeS004G014082F03AtanPositive.lo = N3.frac (2601569687727925450080382557413186548530960147767007263333159889016626250191632638041815721690805728440993773287071051243399303272864732699729786381718808912337702851766181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G014082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9225354b9a166bb3 : q11EdgeS004G014082F03AtanPositive.hi = N3.frac (2601569687729863006391196034173780662933536308467418364095430774067304793013513952894204114179813847921954060190689804984454864101413763792771390837085511230239134549481563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G014082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F03AtanPositive_exact : atanP q11EdgeS004G014082F03AtanMagnitude = q11EdgeS004G014082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G014082F03AtanMagnitude q11EdgeS004G014082F03AtanReduced q11EdgeS004G014082F03AtanShifted q11EdgeS004G014082F03AtanPositive
    q11EdgeS004G014082F03AtanReduced_exact q11EdgeS004G014082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082F03AtanMagnitude = N3.frac (457305063408295803689) (57657768850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (57657768850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57657768849999999999 rfl
  have hInt7 : (1 : Int) * 57657768850000000000 < (457305063408295803689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399647294558295803688 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G014082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G014082F03AtanShifted.lo = N3.frac (225746349679865622764894489243179702324862724598832387832496673095124660222062106974759645723678783199754347603775926313111061289576844984866410388399064930469912263845797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f893cbb5c40406f7
  have hBridge24 : q11EdgeS004G014082F03AtanShifted.hi = N3.frac (225746349681803179066708339543038849043433506277417365315251039532277211012554575411383246534278176769782206448995000320349380254934595352895185783639460636427546138974299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a5e2055de2405c78
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (225746349681803179066708339543038849043433506277417365315251039532277211012554575411383246534278176769782206448995000320349380254934595352895185783639460636427546138974299 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2601569687727925450080382557413186548530960147767007263333159889016626250191632638041815721690805728440993773287071051243399303272864732699729786381718808912337702851766181 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G014082F03AtanShifted.hi) = N3.frac (2601569687727925450080382557413186548530960147767007263333159889016626250191632638041815721690805728440993773287071051243399303272864732699729786381718808912337702851766181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (225746349679865622764894489243179702324862724598832387832496673095124660222062106974759645723678783199754347603775926313111061289576844984866410388399064930469912263845797 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2601569687729863006391196034173780662933536308467418364095430774067304793013513952894204114179813847921954060190689804984454864101413763792771390837085511230239134549481563 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G014082F03AtanShifted.lo) = N3.frac (2601569687729863006391196034173780662933536308467418364095430774067304793013513952894204114179813847921954060190689804984454864101413763792771390837085511230239134549481563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G014082F03AtanPositive.lo = N3.frac (2601569687727925450080382557413186548530960147767007263333159889016626250191632638041815721690805728440993773287071051243399303272864732699729786381718808912337702851766181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bcc655ee3c8ee868
  have hBridge46 : q11EdgeS004G014082F03AtanPositive.hi = N3.frac (2601569687729863006391196034173780662933536308467418364095430774067304793013513952894204114179813847921954060190689804984454864101413763792771390837085511230239134549481563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9225354b9a166bb3
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2601569687727925450080382557413186548530960147767007263333159889016626250191632638041815721690805728440993773287071051243399303272864732699729786381718808912337702851766181 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2601569687727925450080382557413186548530960147767007263333159889016626250191632638041815721690805728440993773287071051243399303272864732699729786381718808912337702851766181 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G014082F03AtanShifted.hi) = q11EdgeS004G014082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2601569687729863006391196034173780662933536308467418364095430774067304793013513952894204114179813847921954060190689804984454864101413763792771390837085511230239134549481563 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2601569687729863006391196034173780662933536308467418364095430774067304793013513952894204114179813847921954060190689804984454864101413763792771390837085511230239134549481563 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G014082F03AtanShifted.lo) = q11EdgeS004G014082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G014082F03AtanValue_exact : atanI q11EdgeS004G014082F03AtanArgument = q11EdgeS004G014082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G014082F03AtanArgument q11EdgeS004G014082F03AtanMagnitude q11EdgeS004G014082F03AtanPositive q11EdgeS004G014082F03AtanValue
    q11EdgeS004G014082F03AtanMagnitude_exact q11EdgeS004G014082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082F03AtanArgument = N3.frac (457305063408295803689) (57657768850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (57657768850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57657768849999999999 rfl
  have hInt7 : (0 : Int) * 57657768850000000000 ≤ (457305063408295803689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 457305063408295803689 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G014082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G014082F03AtanPositive.lo = N3.frac (2601569687727925450080382557413186548530960147767007263333159889016626250191632638041815721690805728440993773287071051243399303272864732699729786381718808912337702851766181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bcc655ee3c8ee868
  have hBridge10 : q11EdgeS004G014082F03AtanPositive.hi = N3.frac (2601569687729863006391196034173780662933536308467418364095430774067304793013513952894204114179813847921954060190689804984454864101413763792771390837085511230239134549481563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9225354b9a166bb3
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1589208249145 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2601569687727925450080382557413186548530960147767007263333159889016626250191632638041815721690805728440993773287071051243399303272864732699729786381718808912337702851766181 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1705106034190052538489294249748816021998705464919609954567570400093592867741983492280629369454764670905225042432621055791053876815055904884624986276803751962030907857043456 rfl
  have hInt13 : (2601569687727925450080382557413186548530960147767007263333159889016626250191632638041815721690805728440993773287071051243399303272864732699729786381718808912337702851766181 : Int) * 1099511627776 < ((1589208249145 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 94819257956940998311781554616408633904598257785588451710198883059365467939761689905856242225171275858223330205635089211511935210205417504134578240572248037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS004G014082F03AtanPositive.lo) = N3.frac (1589208249145) 1099511627776 := root129_rdn_cert (1589208249145 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1589208249148 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2601569687729863006391196034173780662933536308467418364095430774067304793013513952894204114179813847921954060190689804984454864101413763792771390837085511230239134549481563 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 235621143106252688645924820640046929713667691013628370335780705190121120407219714864947784286234070388159047904598052840450682102344281718082661787087142237953751030693887 rfl
  have hInt17 : (2601569687729863006391196034173780662933536308467418364095430774067304793013513952894204114179813847921954060190689804984454864101413763792771390837085511230239134549481563 : Int) * 1099511627776 ≤ (1589208249148 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1564304149040740848155150983725177726189636031691570035941988577962837215274525467321537827393701876375289324733658092162115129922917040670676902730288857762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS004G014082F03AtanPositive.hi) = N3.frac (1589208249148) 1099511627776 := root129_rup_cert (1589208249148 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G014082F03AtanValue.lo = N3.frac (1589208249145) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G014082F03AtanValue.hi = N3.frac (397302062287) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1589208249145 : Int) * 1099511627776 = (1589208249145 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G014082F03AtanPositive.lo) = q11EdgeS004G014082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1589208249148 : Int) * 274877906944 = (397302062287 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G014082F03AtanPositive.hi) = q11EdgeS004G014082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G014082F03 : EV := ⟨⟨((5686184137317 : Rat) / 1099511627776), ((2843092068663 : Rat) / 549755813888)⟩, ⟨((1908941951011 : Rat) / 1099511627776), ((477235487753 : Rat) / 274877906944)⟩, ⟨((1589208249145 : Rat) / 1099511627776), ((397302062287 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G014082F03AtU_exact : edge q11EdgeS004G014082F03U q11EdgeS004G014082Y = q11EdgeS004G014082F03 := by
  refine q11Edge082_exact q11EdgeS004G014082F03U q11EdgeS004G014082Y q11EdgeS004G014082F03LogArgument q11EdgeS004G014082F03AtanArgument q11EdgeS004G014082F03LogValue q11EdgeS004G014082F03AtanValue q11EdgeS004G014082F03
    q11EdgeS004G014082F03LogArgument_exact q11EdgeS004G014082F03AtanArgument_exact q11EdgeS004G014082F03LogValue_exact q11EdgeS004G014082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082F03U = N3.frac (31554049375172410454541) (5603632866192731045000) := rfl
  have hBridge5 : q11EdgeS004G014082Y = N3.frac (795677210130000000) (1120726573238546209) := rfl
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
  have hInt17 : 0 < (5603632866192731045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5603632866192731044999 rfl
  have hInt18 : (0 : Int) * 5603632866192731045000 ≤ (31554049375172410454541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31554049375172410454541 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G014082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1120726573238546209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1120726573238546208 rfl
  have hInt22 : (0 : Int) * 1120726573238546209 ≤ (795677210130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 795677210130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G014082F03LogValue.lo = N3.frac (1908941951011) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G014082F03LogValue.hi = N3.frac (477235487753) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1908941951011 : Int) * (1099511627776 : Int) = (1908941951011 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F03LogValue.lo) = N3.frac (1908941951011) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (477235487753 : Int) * (274877906944 : Int) = (477235487753 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F03LogValue.hi) = N3.frac (477235487753) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G014082F03AtanValue.lo = N3.frac (1589208249145) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G014082F03AtanValue.hi = N3.frac (397302062287) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1908941951011 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (809430323235 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F03LogValue.lo) - (1 : Rat)) = N3.frac (809430323235) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1232251898833332422205383901184000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (31554049375172410454541 : Int) * (809430323235 : Int) * (1232251898833332422205383901184000 : Int) = (5108160877023790795614642980712027 : Int) * 5603632866192731045000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G014082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F03LogValue.lo) - (1 : Rat))) = N3.frac (5108160877023790795614642980712027) (1232251898833332422205383901184000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9626967959635409548479561728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (795677210130000000 : Int) * (1589208249145 : Int) * (9626967959635409548479561728 : Int) = (9878881140588090295616015625 : Int) * 1120726573238546209 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G014082Y * q11EdgeS004G014082F03AtanValue.lo) = N3.frac (9878881140588090295616015625) (9626967959635409548479561728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1232251898833332422205383901184000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9626967959635409548479561728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1232251898833332422205383901184000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((5108160877023790795614642980712027 : Int) * 9626967959635409548479561728 + (9878881140588090295616015625 : Int) * 1232251898833332422205383901184000) * (1232251898833332422205383901184000 : Int) = (6372657663019066353453492980712027 : Int) * 1232251898833332422205383901184000 * 9626967959635409548479561728 := rfl
  have hBridge57 : ((q11EdgeS004G014082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082F03AtanValue.lo)) = N3.frac (6372657663019066353453492980712027) (1232251898833332422205383901184000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((477235487753 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (202357580809 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F03LogValue.hi) - (1 : Rat)) = N3.frac (202357580809) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1540314873541665527756729876480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (31554049375172410454541 : Int) * (202357580809 : Int) * (1540314873541665527756729876480000 : Int) = (6385201096287627006862096828503669 : Int) * 5603632866192731045000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS004G014082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F03LogValue.hi) - (1 : Rat))) = N3.frac (6385201096287627006862096828503669) (1540314873541665527756729876480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (185133999223757875932299264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (795677210130000000 : Int) * (397302062287 : Int) * (185133999223757875932299264 : Int) = (189978483473206518850546875 : Int) * 1120726573238546209 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G014082Y * q11EdgeS004G014082F03AtanValue.hi) = N3.frac (189978483473206518850546875) (185133999223757875932299264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1540314873541665527756729876480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (185133999223757875932299264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1540314873541665527756729876480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((6385201096287627006862096828503669 : Int) * 185133999223757875932299264 + (189978483473206518850546875 : Int) * 1540314873541665527756729876480000) * (1540314873541665527756729876480000 : Int) = (7965822078784705243698646828503669 : Int) * 1540314873541665527756729876480000 * 185133999223757875932299264 := rfl
  have hBridge77 : ((q11EdgeS004G014082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082F03AtanValue.hi)) = N3.frac (7965822078784705243698646828503669) (1540314873541665527756729876480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1232251898833332422205383901184000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5686184137317 : Int) * 1232251898833332422205383901184000 ≤ (6372657663019066353453492980712027 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 446246887195753588927963387133952 rfl
  have hInt80 : (6372657663019066353453492980712027 : Int) * 1099511627776 < ((5686184137317 : Int)+1) * 1232251898833332422205383901184000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 786005011637578833277420514050047 rfl
  have hBridge81 : (rdn ((q11EdgeS004G014082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082F03AtanValue.lo))) = N3.frac (5686184137317) 1099511627776 := root129_rdn_cert (5686184137317 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1540314873541665527756729876480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5686184137326 : Int)-1) * 1540314873541665527756729876480000 < (7965822078784705243698646828503669 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 189511960370026061126408962310143 rfl
  have hInt84 : (7965822078784705243698646828503669 : Int) * 1099511627776 ≤ (5686184137326 : Int) * 1540314873541665527756729876480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1350802913171639466630320914169856 rfl
  have hBridge85 : (rup ((q11EdgeS004G014082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082F03AtanValue.hi))) = N3.frac (5686184137326) 1099511627776 := root129_rup_cert (5686184137326 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G014082F03.g.lo = N3.frac (5686184137317) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5686184137317 : Int) * 1099511627776 = (5686184137317 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G014082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082F03AtanValue.lo))) = q11EdgeS004G014082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G014082F03.g.hi = N3.frac (2843092068663) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5686184137326 : Int) * 549755813888 = (2843092068663 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G014082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082F03AtanValue.hi))) = q11EdgeS004G014082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G014082F03.l.lo = N3.frac (1908941951011) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1908941951011 : Int) * 1099511627776 = (1908941951011 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F03LogValue.lo) = q11EdgeS004G014082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G014082F03.l.hi = N3.frac (477235487753) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (477235487753 : Int) * 274877906944 = (477235487753 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F03LogValue.hi) = q11EdgeS004G014082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G014082F03.a.lo = N3.frac (1589208249145) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1589208249145 : Int) * 1099511627776 = (1589208249145 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G014082F03AtanValue.lo = q11EdgeS004G014082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G014082F03.a.hi = N3.frac (397302062287) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (397302062287 : Int) * 274877906944 = (397302062287 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G014082F03AtanValue.hi = q11EdgeS004G014082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G014082F03_exact : edge (q11EdgeS004G014082X + frequencyEdge 3) q11EdgeS004G014082Y = q11EdgeS004G014082F03 := by
  rw [q11EdgeS004G014082F03U_exact]
  exact q11EdgeS004G014082F03AtU_exact

end Li2Lean.P0.Q11Data
end
