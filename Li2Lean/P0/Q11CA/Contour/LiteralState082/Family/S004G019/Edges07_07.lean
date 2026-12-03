/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G019.Coordinates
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
def q11EdgeS004G019082P07U : Rat := ((27377527991312953403 : Rat) / 28652346305432125625)
def q11EdgeS004G019082P07LogArgument : Rat := ((1228360770423039526933682846578449280409 : Rat) / 820956948806409979134715863805781640625)
def q11EdgeS004G019082P07AtanArgument : Rat := ((27377527991312953403 : Rat) / 21882224098750000000)
theorem q11EdgeS004G019082P07U_exact : q11EdgeS004G019082X - pinnedEdge 7 = q11EdgeS004G019082P07U := by
  have hBridge1 : q11EdgeS004G019082X = N3.frac (476891340679392757849) (229218770443457005000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28652346305432125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((476891340679392757849 : Int) * 32 - (36 : Int) * 229218770443457005000) * (28652346305432125625 : Int) = (27377527991312953403 : Int) * 229218770443457005000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G019082X - pinnedEdge 7) = N3.frac (27377527991312953403) (28652346305432125625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G019082P07U = N3.frac (27377527991312953403) (28652346305432125625) := rfl
  have hInt9 : (28652346305432125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (28652346305432125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (27377527991312953403 : Int) * 28652346305432125625 = (27377527991312953403 : Int) * 28652346305432125625 := rfl
  have hBridge12 : (q11EdgeS004G019082X - pinnedEdge 7) = q11EdgeS004G019082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G019082P07LogArgument_exact : q11EdgeS004G019082P07U ^ 2 + q11EdgeS004G019082Y ^ 2 = q11EdgeS004G019082P07LogArgument := by
  have hBridge1 : q11EdgeS004G019082P07U = N3.frac (27377527991312953403) (28652346305432125625) := rfl
  have hInt2 : (28652346305432125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (28652346305432125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (820956948806409979134715863805781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27377527991312953403 : Int) * (27377527991312953403 : Int) * (820956948806409979134715863805781640625 : Int) = (749529038915124277182120346578449280409 : Int) * 28652346305432125625 * 28652346305432125625 := rfl
  have hBridge6 : (q11EdgeS004G019082P07U * q11EdgeS004G019082P07U) = N3.frac (749529038915124277182120346578449280409) (820956948806409979134715863805781640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P07U ^ 2) = (q11EdgeS004G019082P07U * q11EdgeS004G019082P07U) := pow_two q11EdgeS004G019082P07U
  have hBridge8 : (q11EdgeS004G019082P07U ^ 2) = N3.frac (749529038915124277182120346578449280409) (820956948806409979134715863805781640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082Y = N3.frac (35011558558000000) (45843754088691401) := rfl
  have hInt10 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2101649788944409546584872611342801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (35011558558000000 : Int) * (35011558558000000 : Int) * (2101649788944409546584872611342801 : Int) = (1225809232660263039364000000000000 : Int) * 45843754088691401 * 45843754088691401 := rfl
  have hBridge14 : (q11EdgeS004G019082Y * q11EdgeS004G019082Y) = N3.frac (1225809232660263039364000000000000) (2101649788944409546584872611342801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G019082Y ^ 2) = (q11EdgeS004G019082Y * q11EdgeS004G019082Y) := pow_two q11EdgeS004G019082Y
  have hBridge16 : (q11EdgeS004G019082Y ^ 2) = N3.frac (1225809232660263039364000000000000) (2101649788944409546584872611342801) := hBridge15.trans hBridge14
  have hInt17 : (820956948806409979134715863805781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2101649788944409546584872611342801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (820956948806409979134715863805781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((749529038915124277182120346578449280409 : Int) * 2101649788944409546584872611342801 + (1225809232660263039364000000000000 : Int) * 820956948806409979134715863805781640625) * (820956948806409979134715863805781640625 : Int) = (1228360770423039526933682846578449280409 : Int) * 820956948806409979134715863805781640625 * 2101649788944409546584872611342801 := rfl
  have hBridge21 : ((q11EdgeS004G019082P07U ^ 2) + (q11EdgeS004G019082Y ^ 2)) = N3.frac (1228360770423039526933682846578449280409) (820956948806409979134715863805781640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G019082P07LogArgument = N3.frac (1228360770423039526933682846578449280409) (820956948806409979134715863805781640625) := rfl
  have hInt23 : (820956948806409979134715863805781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (820956948806409979134715863805781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1228360770423039526933682846578449280409 : Int) * 820956948806409979134715863805781640625 = (1228360770423039526933682846578449280409 : Int) * 820956948806409979134715863805781640625 := rfl
  have hBridge26 : ((q11EdgeS004G019082P07U ^ 2) + (q11EdgeS004G019082Y ^ 2)) = q11EdgeS004G019082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G019082P07AtanArgument_exact : q11EdgeS004G019082P07U / q11EdgeS004G019082Y = q11EdgeS004G019082P07AtanArgument := by
  have hBridge1 : q11EdgeS004G019082P07U = N3.frac (27377527991312953403) (28652346305432125625) := rfl
  have hBridge2 : q11EdgeS004G019082Y = N3.frac (35011558558000000) (45843754088691401) := rfl
  have hInt3 : (28652346305432125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21882224098750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (35011558558000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (27377527991312953403 : Int) * 45843754088691401 * (21882224098750000000 : Int) = (27377527991312953403 : Int) * 28652346305432125625 * (35011558558000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G019082P07U / q11EdgeS004G019082Y) = N3.frac (27377527991312953403) (21882224098750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G019082P07AtanArgument = N3.frac (27377527991312953403) (21882224098750000000) := rfl
  have hInt10 : (21882224098750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (21882224098750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (27377527991312953403 : Int) * 21882224098750000000 = (27377527991312953403 : Int) * 21882224098750000000 := rfl
  have hBridge13 : (q11EdgeS004G019082P07U / q11EdgeS004G019082Y) = q11EdgeS004G019082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G019082P07LogK : Int := 1
def q11EdgeS004G019082P07LogDown : Rat := ((25705461629 : Rat) / 34359738368)
def q11EdgeS004G019082P07LogUp : Rat := ((822574772129 : Rat) / 1099511627776)
def q11EdgeS004G019082P07LogY : Rat := ((-8654276739 : Rat) / 60065199997)
theorem q11EdgeS004G019082P07LogK_exact : logRed q11EdgeS004G019082P07LogArgument = q11EdgeS004G019082P07LogK := by
  have hBridge1 : q11EdgeS004G019082P07LogArgument = N3.frac (1228360770423039526933682846578449280409) (820956948806409979134715863805781640625) := rfl
  have hInt2 : (820956948806409979134715863805781640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (393099172837942808062020179277525961114 : Int) * 1228360770423039526933682846578449280409 + (-588176521925926357186509430355243302105 : Int) * 820956948806409979134715863805781640625 = 1 := rfl
  have hBridge4 : q11EdgeS004G019082P07LogArgument.num = (1228360770423039526933682846578449280409 : Int) ∧ q11EdgeS004G019082P07LogArgument.den = (820956948806409979134715863805781640625 : Nat) := N3.canonical hInt2 (393099172837942808062020179277525961114) (-588176521925926357186509430355243302105) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 1228360770423039526933682846578449280409 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1228360770423039526933682846578449280409 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1228360770423039526933682846578449280409 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 129 ≤ 820956948806409979134715863805781640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (820956948806409979134715863805781640625 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 820956948806409979134715863805781640625 = 129 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (820956948806409979134715863805781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (820956948806409979134715863805781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1228360770423039526933682846578449280409 : Int) * 1 * (820956948806409979134715863805781640625 : Int) = (1228360770423039526933682846578449280409 : Int) * 820956948806409979134715863805781640625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G019082P07LogArgument / pow2z (0 : Int)) = N3.frac (1228360770423039526933682846578449280409) (820956948806409979134715863805781640625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (820956948806409979134715863805781640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 820956948806409979134715863805781640624 rfl
  have hInt41 : (4 : Int) * 820956948806409979134715863805781640625 < (1228360770423039526933682846578449280409 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 401254516043478664262185084512221278726 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G019082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (129 : Int) - 129 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G019082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G019082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1228360770423039526933682846578449280409 : Int) - (Nat.log2 820956948806409979134715863805781640625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G019082P07LogArgument (0) he hBridge42
theorem q11EdgeS004G019082P07LogDown_exact : rdn (q11EdgeS004G019082P07LogArgument / pow2z q11EdgeS004G019082P07LogK) = q11EdgeS004G019082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G019082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G019082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G019082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P07LogArgument = N3.frac (1228360770423039526933682846578449280409) (820956948806409979134715863805781640625) := rfl
  have hInt10 : (820956948806409979134715863805781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1641913897612819958269431727611563281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1228360770423039526933682846578449280409 : Int) * 1 * (1641913897612819958269431727611563281250 : Int) = (1228360770423039526933682846578449280409 : Int) * 820956948806409979134715863805781640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P07LogArgument / pow2z q11EdgeS004G019082P07LogK) = N3.frac (1228360770423039526933682846578449280409) (1641913897612819958269431727611563281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1641913897612819958269431727611563281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (822574772128 : Int) * 1641913897612819958269431727611563281250 ≤ (1228360770423039526933682846578449280409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1355926047474348075865008612284732040384 rfl
  have hInt18 : (1228360770423039526933682846578449280409 : Int) * 1099511627776 < ((822574772128 : Int)+1) * 1641913897612819958269431727611563281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 285987850138471882404423115326831240865 rfl
  have hBridge19 : (rdn (q11EdgeS004G019082P07LogArgument / pow2z q11EdgeS004G019082P07LogK)) = N3.frac (822574772128) 1099511627776 := root129_rdn_cert (822574772128 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G019082P07LogDown = N3.frac (25705461629) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (822574772128 : Int) * 34359738368 = (25705461629 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G019082P07LogArgument / pow2z q11EdgeS004G019082P07LogK)) = q11EdgeS004G019082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G019082P07LogUp_exact : rup (q11EdgeS004G019082P07LogArgument / pow2z q11EdgeS004G019082P07LogK) = q11EdgeS004G019082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G019082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G019082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G019082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P07LogArgument = N3.frac (1228360770423039526933682846578449280409) (820956948806409979134715863805781640625) := rfl
  have hInt10 : (820956948806409979134715863805781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1641913897612819958269431727611563281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1228360770423039526933682846578449280409 : Int) * 1 * (1641913897612819958269431727611563281250 : Int) = (1228360770423039526933682846578449280409 : Int) * 820956948806409979134715863805781640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P07LogArgument / pow2z q11EdgeS004G019082P07LogK) = N3.frac (1228360770423039526933682846578449280409) (1641913897612819958269431727611563281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1641913897612819958269431727611563281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((822574772129 : Int)-1) * 1641913897612819958269431727611563281250 < (1228360770423039526933682846578449280409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1355926047474348075865008612284732040383 rfl
  have hInt18 : (1228360770423039526933682846578449280409 : Int) * 1099511627776 ≤ (822574772129 : Int) * 1641913897612819958269431727611563281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 285987850138471882404423115326831240866 rfl
  have hBridge19 : (rup (q11EdgeS004G019082P07LogArgument / pow2z q11EdgeS004G019082P07LogK)) = N3.frac (822574772129) 1099511627776 := root129_rup_cert (822574772129 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G019082P07LogUp = N3.frac (822574772129) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (822574772129 : Int) * 1099511627776 = (822574772129 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G019082P07LogArgument / pow2z q11EdgeS004G019082P07LogK)) = q11EdgeS004G019082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G019082P07LogY_exact : logCoordinate q11EdgeS004G019082P07LogDown = q11EdgeS004G019082P07LogY := by
  have hBridge1 : q11EdgeS004G019082P07LogDown = N3.frac (25705461629) (34359738368) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((25705461629 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-8654276739 : Int) * 34359738368 * 1 := rfl
  have hBridge7 : (q11EdgeS004G019082P07LogDown - (1 : Rat)) = N3.frac (-8654276739) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((25705461629 : Int) * 1 + (1 : Int) * 34359738368) * (34359738368 : Int) = (60065199997 : Int) * 34359738368 * 1 := rfl
  have hBridge13 : (q11EdgeS004G019082P07LogDown + (1 : Rat)) = N3.frac (60065199997) (34359738368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (60065199997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (60065199997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-8654276739 : Int) * 34359738368 * (60065199997 : Int) = (-8654276739 : Int) * 34359738368 * (60065199997 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G019082P07LogDown - (1 : Rat)) / (q11EdgeS004G019082P07LogDown + (1 : Rat))) = N3.frac (-8654276739) (60065199997) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G019082P07LogDown = ((q11EdgeS004G019082P07LogDown - (1 : Rat)) / (q11EdgeS004G019082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G019082P07LogDown = N3.frac (-8654276739) (60065199997) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G019082P07LogY = N3.frac (-8654276739) (60065199997) := rfl
  have hInt23 : (60065199997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (60065199997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-8654276739 : Int) * 60065199997 = (-8654276739 : Int) * 60065199997 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G019082P07LogDown = q11EdgeS004G019082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G019082P07LogH0 : Rat := ((236985964088904779139603406682510264332980524203972310687557994907394907133197183669882798958295279724607306988 : Rat) / 235336886895760294283515611868309746751195429641096682351496800842229687412543150278580142371895634173362733865)
def q11EdgeS004G019082P07LogH1 : Rat := ((66054237398968334983518973309899182337354917175280501366466999500211908375088647617050689 : Rat) / 195688544917372168606902016480506947523964484943689048854134378513527139430104046231577955)
def q11EdgeS004G019082P07LogH2 : Rat := ((3670498006432230304079944245737598577726223760320334548196965856608 : Rat) / 18079994511981014107635883976023801235124761744576896519601284280665)
def q11EdgeS004G019082P07LogH3 : Rat := ((145531766533519922829727596590549326184366695 : Rat) / 1002264700852945233989208695275324817796806237)
def q11EdgeS004G019082P07LogH4 : Rat := ((40360179310352465067188 : Rat) / 357174996817281271200891)
def q11EdgeS004G019082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G019082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G019082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G019082P07LogP1 : Rat := ((74896505875196474121 : Rat) / 3607828250679608800009)
def q11EdgeS004G019082P07LogP2 : Rat := ((5609486592313339965940562523830222722641 : Rat) / 13016424686401886155704009029549672958400081)
def q11EdgeS004G019082P07LogP3 : Rat := ((420130945518031915547425689793237445608955236578540117273561 : Rat) / 46961024706444192487365932405256626584739640895004926024938400729)
def q11EdgeS004G019082P07LogP4 : Rat := ((31466339829343127139460826226982262576536053827886949582137566135675434814014881 : Rat) / 169427311616772440352296118164941080107328558392804371302280847197858995177579260806561)
def q11EdgeS004G019082P07LogP5 : Rat := ((2356718905899326340650557196753647922831205279191967274615037790845338046248631264950302247225394601 : Rat) / 611264641287689076061079511346259082470637479587264110003887794395401785487125065658649720446482166684059049)
def q11EdgeS004G019082P07LogP6 : Rat := ((176510011381875501706557360265954587373401309855513929124612717625935637360559752885643551017576697925697714968109620721 : Rat) / 2205337841479261855183019596057797224651812929492817100762694788849017788054630546268702415673001245807854118655905938920187731441)
theorem q11EdgeS004G019082P07LogH6_exact : hsum (q11EdgeS004G019082P07LogY ^ 2) 6 0 = q11EdgeS004G019082P07LogH6 := by
  have hBridge1 : q11EdgeS004G019082P07LogY = N3.frac (-8654276739) (60065199997) := rfl
  have hInt2 : (60065199997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (60065199997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3607828250679608800009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8654276739 : Int) * (-8654276739 : Int) * (3607828250679608800009 : Int) = (74896505875196474121 : Int) * 60065199997 * 60065199997 := rfl
  have hBridge6 : (q11EdgeS004G019082P07LogY * q11EdgeS004G019082P07LogY) = N3.frac (74896505875196474121) (3607828250679608800009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P07LogY ^ 2) = (q11EdgeS004G019082P07LogY * q11EdgeS004G019082P07LogY) := pow_two q11EdgeS004G019082P07LogY
  have hBridge8 : (q11EdgeS004G019082P07LogY ^ 2) = N3.frac (74896505875196474121) (3607828250679608800009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G019082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G019082P07LogH5_exact : hsum (q11EdgeS004G019082P07LogY ^ 2) 5 1 = q11EdgeS004G019082P07LogH5 := by
  have hBridge1 : q11EdgeS004G019082P07LogY = N3.frac (-8654276739) (60065199997) := rfl
  have hInt2 : (60065199997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (60065199997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3607828250679608800009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8654276739 : Int) * (-8654276739 : Int) * (3607828250679608800009 : Int) = (74896505875196474121 : Int) * 60065199997 * 60065199997 := rfl
  have hBridge6 : (q11EdgeS004G019082P07LogY * q11EdgeS004G019082P07LogY) = N3.frac (74896505875196474121) (3607828250679608800009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P07LogY ^ 2) = (q11EdgeS004G019082P07LogY * q11EdgeS004G019082P07LogY) := pow_two q11EdgeS004G019082P07LogY
  have hBridge8 : (q11EdgeS004G019082P07LogY ^ 2) = N3.frac (74896505875196474121) (3607828250679608800009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3607828250679608800009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74896505875196474121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3607828250679608800009 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G019082P07LogY ^ 2) * q11EdgeS004G019082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G019082P07LogY ^ 2) * q11EdgeS004G019082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G019082P07LogY ^ 2) * q11EdgeS004G019082P07LogH6)) = q11EdgeS004G019082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082P07LogY ^ 2) 5 0 q11EdgeS004G019082P07LogH6 q11EdgeS004G019082P07LogH5 q11EdgeS004G019082P07LogH6_exact hBridge32
theorem q11EdgeS004G019082P07LogH4_exact : hsum (q11EdgeS004G019082P07LogY ^ 2) 4 2 = q11EdgeS004G019082P07LogH4 := by
  have hBridge1 : q11EdgeS004G019082P07LogY = N3.frac (-8654276739) (60065199997) := rfl
  have hInt2 : (60065199997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (60065199997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3607828250679608800009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8654276739 : Int) * (-8654276739 : Int) * (3607828250679608800009 : Int) = (74896505875196474121 : Int) * 60065199997 * 60065199997 := rfl
  have hBridge6 : (q11EdgeS004G019082P07LogY * q11EdgeS004G019082P07LogY) = N3.frac (74896505875196474121) (3607828250679608800009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P07LogY ^ 2) = (q11EdgeS004G019082P07LogY * q11EdgeS004G019082P07LogY) := pow_two q11EdgeS004G019082P07LogY
  have hBridge8 : (q11EdgeS004G019082P07LogY ^ 2) = N3.frac (74896505875196474121) (3607828250679608800009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P07LogH4 = N3.frac (40360179310352465067188) (357174996817281271200891) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3607828250679608800009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39686110757475696800099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74896505875196474121 : Int) * (1 : Int) * (39686110757475696800099 : Int) = (74896505875196474121 : Int) * 3607828250679608800009 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G019082P07LogY ^ 2) * q11EdgeS004G019082P07LogH5) = N3.frac (74896505875196474121) (39686110757475696800099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39686110757475696800099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (357174996817281271200891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39686110757475696800099 + (74896505875196474121 : Int) * 9) * (357174996817281271200891 : Int) = (40360179310352465067188 : Int) * 9 * 39686110757475696800099 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G019082P07LogY ^ 2) * q11EdgeS004G019082P07LogH5)) = N3.frac (40360179310352465067188) (357174996817281271200891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (357174996817281271200891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (357174996817281271200891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40360179310352465067188 : Int) * 357174996817281271200891 = (40360179310352465067188 : Int) * 357174996817281271200891 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G019082P07LogY ^ 2) * q11EdgeS004G019082P07LogH5)) = q11EdgeS004G019082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082P07LogY ^ 2) 4 1 q11EdgeS004G019082P07LogH5 q11EdgeS004G019082P07LogH4 q11EdgeS004G019082P07LogH5_exact hBridge32
theorem q11EdgeS004G019082P07LogH3_exact : hsum (q11EdgeS004G019082P07LogY ^ 2) 3 3 = q11EdgeS004G019082P07LogH3 := by
  have hBridge1 : q11EdgeS004G019082P07LogY = N3.frac (-8654276739) (60065199997) := rfl
  have hInt2 : (60065199997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (60065199997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3607828250679608800009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8654276739 : Int) * (-8654276739 : Int) * (3607828250679608800009 : Int) = (74896505875196474121 : Int) * 60065199997 * 60065199997 := rfl
  have hBridge6 : (q11EdgeS004G019082P07LogY * q11EdgeS004G019082P07LogY) = N3.frac (74896505875196474121) (3607828250679608800009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P07LogY ^ 2) = (q11EdgeS004G019082P07LogY * q11EdgeS004G019082P07LogY) := pow_two q11EdgeS004G019082P07LogY
  have hBridge8 : (q11EdgeS004G019082P07LogY ^ 2) = N3.frac (74896505875196474121) (3607828250679608800009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P07LogH3 = N3.frac (145531766533519922829727596590549326184366695) (1002264700852945233989208695275324817796806237) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082P07LogH4 = N3.frac (40360179310352465067188) (357174996817281271200891) := rfl
  have hInt19 : (3607828250679608800009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (357174996817281271200891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (143180671550420747712744099325046402542400891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74896505875196474121 : Int) * (40360179310352465067188 : Int) * (143180671550420747712744099325046402542400891 : Int) = (335870711871310730997642466500417663137972 : Int) * 3607828250679608800009 * 357174996817281271200891 := rfl
  have hBridge23 : ((q11EdgeS004G019082P07LogY ^ 2) * q11EdgeS004G019082P07LogH4) = N3.frac (335870711871310730997642466500417663137972) (143180671550420747712744099325046402542400891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (143180671550420747712744099325046402542400891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1002264700852945233989208695275324817796806237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 143180671550420747712744099325046402542400891 + (335870711871310730997642466500417663137972 : Int) * 7) * (1002264700852945233989208695275324817796806237 : Int) = (145531766533519922829727596590549326184366695 : Int) * 7 * 143180671550420747712744099325046402542400891 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G019082P07LogY ^ 2) * q11EdgeS004G019082P07LogH4)) = N3.frac (145531766533519922829727596590549326184366695) (1002264700852945233989208695275324817796806237) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1002264700852945233989208695275324817796806237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1002264700852945233989208695275324817796806237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (145531766533519922829727596590549326184366695 : Int) * 1002264700852945233989208695275324817796806237 = (145531766533519922829727596590549326184366695 : Int) * 1002264700852945233989208695275324817796806237 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G019082P07LogY ^ 2) * q11EdgeS004G019082P07LogH4)) = q11EdgeS004G019082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082P07LogY ^ 2) 3 2 q11EdgeS004G019082P07LogH4 q11EdgeS004G019082P07LogH3 q11EdgeS004G019082P07LogH4_exact hBridge32
theorem q11EdgeS004G019082P07LogH2_exact : hsum (q11EdgeS004G019082P07LogY ^ 2) 2 4 = q11EdgeS004G019082P07LogH2 := by
  have hBridge1 : q11EdgeS004G019082P07LogY = N3.frac (-8654276739) (60065199997) := rfl
  have hInt2 : (60065199997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (60065199997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3607828250679608800009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8654276739 : Int) * (-8654276739 : Int) * (3607828250679608800009 : Int) = (74896505875196474121 : Int) * 60065199997 * 60065199997 := rfl
  have hBridge6 : (q11EdgeS004G019082P07LogY * q11EdgeS004G019082P07LogY) = N3.frac (74896505875196474121) (3607828250679608800009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P07LogY ^ 2) = (q11EdgeS004G019082P07LogY * q11EdgeS004G019082P07LogY) := pow_two q11EdgeS004G019082P07LogY
  have hBridge8 : (q11EdgeS004G019082P07LogY ^ 2) = N3.frac (74896505875196474121) (3607828250679608800009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P07LogH2 = N3.frac (3670498006432230304079944245737598577726223760320334548196965856608) (18079994511981014107635883976023801235124761744576896519601284280665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082P07LogH3 = N3.frac (145531766533519922829727596590549326184366695) (1002264700852945233989208695275324817796806237) := rfl
  have hInt19 : (3607828250679608800009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1002264700852945233989208695275324817796806237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3615998902396202821527176795204760247024952348915379303920256856133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74896505875196474121 : Int) * (145531766533519922829727596590549326184366695 : Int) * (3615998902396202821527176795204760247024952348915379303920256856133 : Int) = (10899820807205496510553490106567666140254282280991048855341800095 : Int) * 3607828250679608800009 * 1002264700852945233989208695275324817796806237 := rfl
  have hBridge23 : ((q11EdgeS004G019082P07LogY ^ 2) * q11EdgeS004G019082P07LogH3) = N3.frac (10899820807205496510553490106567666140254282280991048855341800095) (3615998902396202821527176795204760247024952348915379303920256856133) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3615998902396202821527176795204760247024952348915379303920256856133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18079994511981014107635883976023801235124761744576896519601284280665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3615998902396202821527176795204760247024952348915379303920256856133 + (10899820807205496510553490106567666140254282280991048855341800095 : Int) * 5) * (18079994511981014107635883976023801235124761744576896519601284280665 : Int) = (3670498006432230304079944245737598577726223760320334548196965856608 : Int) * 5 * 3615998902396202821527176795204760247024952348915379303920256856133 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G019082P07LogY ^ 2) * q11EdgeS004G019082P07LogH3)) = N3.frac (3670498006432230304079944245737598577726223760320334548196965856608) (18079994511981014107635883976023801235124761744576896519601284280665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18079994511981014107635883976023801235124761744576896519601284280665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18079994511981014107635883976023801235124761744576896519601284280665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3670498006432230304079944245737598577726223760320334548196965856608 : Int) * 18079994511981014107635883976023801235124761744576896519601284280665 = (3670498006432230304079944245737598577726223760320334548196965856608 : Int) * 18079994511981014107635883976023801235124761744576896519601284280665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G019082P07LogY ^ 2) * q11EdgeS004G019082P07LogH3)) = q11EdgeS004G019082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082P07LogY ^ 2) 2 3 q11EdgeS004G019082P07LogH3 q11EdgeS004G019082P07LogH2 q11EdgeS004G019082P07LogH3_exact hBridge32
theorem q11EdgeS004G019082P07LogH1_exact : hsum (q11EdgeS004G019082P07LogY ^ 2) 1 5 = q11EdgeS004G019082P07LogH1 := by
  have hBridge1 : q11EdgeS004G019082P07LogY = N3.frac (-8654276739) (60065199997) := rfl
  have hInt2 : (60065199997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (60065199997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3607828250679608800009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8654276739 : Int) * (-8654276739 : Int) * (3607828250679608800009 : Int) = (74896505875196474121 : Int) * 60065199997 * 60065199997 := rfl
  have hBridge6 : (q11EdgeS004G019082P07LogY * q11EdgeS004G019082P07LogY) = N3.frac (74896505875196474121) (3607828250679608800009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P07LogY ^ 2) = (q11EdgeS004G019082P07LogY * q11EdgeS004G019082P07LogY) := pow_two q11EdgeS004G019082P07LogY
  have hBridge8 : (q11EdgeS004G019082P07LogY ^ 2) = N3.frac (74896505875196474121) (3607828250679608800009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P07LogH1 = N3.frac (66054237398968334983518973309899182337354917175280501366466999500211908375088647617050689) (195688544917372168606902016480506947523964484943689048854134378513527139430104046231577955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082P07LogH2 = N3.frac (3670498006432230304079944245737598577726223760320334548196965856608) (18079994511981014107635883976023801235124761744576896519601284280665) := rfl
  have hInt19 : (3607828250679608800009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18079994511981014107635883976023801235124761744576896519601284280665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (65229514972457389535634005493502315841321494981229682951378126171175713143368015410525985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74896505875196474121 : Int) * (3670498006432230304079944245737598577726223760320334548196965856608 : Int) * (65229514972457389535634005493502315841321494981229682951378126171175713143368015410525985 : Int) = (274907475503648482628322605465622165344474064683606138362957776345398410573544068841568 : Int) * 3607828250679608800009 * 18079994511981014107635883976023801235124761744576896519601284280665 := rfl
  have hBridge23 : ((q11EdgeS004G019082P07LogY ^ 2) * q11EdgeS004G019082P07LogH2) = N3.frac (274907475503648482628322605465622165344474064683606138362957776345398410573544068841568) (65229514972457389535634005493502315841321494981229682951378126171175713143368015410525985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (65229514972457389535634005493502315841321494981229682951378126171175713143368015410525985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (195688544917372168606902016480506947523964484943689048854134378513527139430104046231577955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 65229514972457389535634005493502315841321494981229682951378126171175713143368015410525985 + (274907475503648482628322605465622165344474064683606138362957776345398410573544068841568 : Int) * 3) * (195688544917372168606902016480506947523964484943689048854134378513527139430104046231577955 : Int) = (66054237398968334983518973309899182337354917175280501366466999500211908375088647617050689 : Int) * 3 * 65229514972457389535634005493502315841321494981229682951378126171175713143368015410525985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G019082P07LogY ^ 2) * q11EdgeS004G019082P07LogH2)) = N3.frac (66054237398968334983518973309899182337354917175280501366466999500211908375088647617050689) (195688544917372168606902016480506947523964484943689048854134378513527139430104046231577955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (195688544917372168606902016480506947523964484943689048854134378513527139430104046231577955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (195688544917372168606902016480506947523964484943689048854134378513527139430104046231577955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (66054237398968334983518973309899182337354917175280501366466999500211908375088647617050689 : Int) * 195688544917372168606902016480506947523964484943689048854134378513527139430104046231577955 = (66054237398968334983518973309899182337354917175280501366466999500211908375088647617050689 : Int) * 195688544917372168606902016480506947523964484943689048854134378513527139430104046231577955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G019082P07LogY ^ 2) * q11EdgeS004G019082P07LogH2)) = q11EdgeS004G019082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082P07LogY ^ 2) 1 4 q11EdgeS004G019082P07LogH2 q11EdgeS004G019082P07LogH1 q11EdgeS004G019082P07LogH2_exact hBridge32
theorem q11EdgeS004G019082P07LogH0_exact : hsum (q11EdgeS004G019082P07LogY ^ 2) 0 6 = q11EdgeS004G019082P07LogH0 := by
  have hBridge1 : q11EdgeS004G019082P07LogY = N3.frac (-8654276739) (60065199997) := rfl
  have hInt2 : (60065199997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (60065199997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3607828250679608800009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8654276739 : Int) * (-8654276739 : Int) * (3607828250679608800009 : Int) = (74896505875196474121 : Int) * 60065199997 * 60065199997 := rfl
  have hBridge6 : (q11EdgeS004G019082P07LogY * q11EdgeS004G019082P07LogY) = N3.frac (74896505875196474121) (3607828250679608800009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P07LogY ^ 2) = (q11EdgeS004G019082P07LogY * q11EdgeS004G019082P07LogY) := pow_two q11EdgeS004G019082P07LogY
  have hBridge8 : (q11EdgeS004G019082P07LogY ^ 2) = N3.frac (74896505875196474121) (3607828250679608800009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P07LogH0 = N3.frac (236985964088904779139603406682510264332980524203972310687557994907394907133197183669882798958295279724607306988) (235336886895760294283515611868309746751195429641096682351496800842229687412543150278580142371895634173362733865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082P07LogH1 = N3.frac (66054237398968334983518973309899182337354917175280501366466999500211908375088647617050689) (195688544917372168606902016480506947523964484943689048854134378513527139430104046231577955) := rfl
  have hInt19 : (3607828250679608800009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (195688544917372168606902016480506947523964484943689048854134378513527139430104046231577955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (235336886895760294283515611868309746751195429641096682351496800842229687412543150278580142371895634173362733865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74896505875196474121 : Int) * (66054237398968334983518973309899182337354917175280501366466999500211908375088647617050689 : Int) * (235336886895760294283515611868309746751195429641096682351496800842229687412543150278580142371895634173362733865 : Int) = (1649077193144484856087794814200517581785094562875628336061194065165219720654033391302656586399645551244573123 : Int) * 3607828250679608800009 * 195688544917372168606902016480506947523964484943689048854134378513527139430104046231577955 := rfl
  have hBridge23 : ((q11EdgeS004G019082P07LogY ^ 2) * q11EdgeS004G019082P07LogH1) = N3.frac (1649077193144484856087794814200517581785094562875628336061194065165219720654033391302656586399645551244573123) (235336886895760294283515611868309746751195429641096682351496800842229687412543150278580142371895634173362733865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (235336886895760294283515611868309746751195429641096682351496800842229687412543150278580142371895634173362733865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (235336886895760294283515611868309746751195429641096682351496800842229687412543150278580142371895634173362733865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 235336886895760294283515611868309746751195429641096682351496800842229687412543150278580142371895634173362733865 + (1649077193144484856087794814200517581785094562875628336061194065165219720654033391302656586399645551244573123 : Int) * 1) * (235336886895760294283515611868309746751195429641096682351496800842229687412543150278580142371895634173362733865 : Int) = (236985964088904779139603406682510264332980524203972310687557994907394907133197183669882798958295279724607306988 : Int) * 1 * 235336886895760294283515611868309746751195429641096682351496800842229687412543150278580142371895634173362733865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G019082P07LogY ^ 2) * q11EdgeS004G019082P07LogH1)) = N3.frac (236985964088904779139603406682510264332980524203972310687557994907394907133197183669882798958295279724607306988) (235336886895760294283515611868309746751195429641096682351496800842229687412543150278580142371895634173362733865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (235336886895760294283515611868309746751195429641096682351496800842229687412543150278580142371895634173362733865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (235336886895760294283515611868309746751195429641096682351496800842229687412543150278580142371895634173362733865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (236985964088904779139603406682510264332980524203972310687557994907394907133197183669882798958295279724607306988 : Int) * 235336886895760294283515611868309746751195429641096682351496800842229687412543150278580142371895634173362733865 = (236985964088904779139603406682510264332980524203972310687557994907394907133197183669882798958295279724607306988 : Int) * 235336886895760294283515611868309746751195429641096682351496800842229687412543150278580142371895634173362733865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G019082P07LogY ^ 2) * q11EdgeS004G019082P07LogH1)) = q11EdgeS004G019082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082P07LogY ^ 2) 0 5 q11EdgeS004G019082P07LogH1 q11EdgeS004G019082P07LogH0 q11EdgeS004G019082P07LogH1_exact hBridge32
theorem q11EdgeS004G019082P07LogP0_exact : (q11EdgeS004G019082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G019082P07LogP0 := by
  have hBridge1 : q11EdgeS004G019082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G019082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G019082P07LogP1_exact : (q11EdgeS004G019082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G019082P07LogP1 := by
  have hBridge1 : q11EdgeS004G019082P07LogP1 = N3.frac (74896505875196474121) (3607828250679608800009) := rfl
  have hBridge2 : q11EdgeS004G019082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G019082P07LogY = N3.frac (-8654276739) (60065199997) := rfl
  have hInt4 : (60065199997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60065199997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3607828250679608800009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8654276739 : Int) * (-8654276739 : Int) * (3607828250679608800009 : Int) = (74896505875196474121 : Int) * 60065199997 * 60065199997 := rfl
  have hBridge8 : (q11EdgeS004G019082P07LogY * q11EdgeS004G019082P07LogY) = N3.frac (74896505875196474121) (3607828250679608800009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P07LogY ^ 2) = (q11EdgeS004G019082P07LogY * q11EdgeS004G019082P07LogY) := pow_two q11EdgeS004G019082P07LogY
  have hBridge10 : (q11EdgeS004G019082P07LogY ^ 2) = N3.frac (74896505875196474121) (3607828250679608800009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3607828250679608800009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3607828250679608800009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (74896505875196474121 : Int) * (3607828250679608800009 : Int) = (74896505875196474121 : Int) * 1 * 3607828250679608800009 := rfl
  have hBridge15 : (q11EdgeS004G019082P07LogP0 * (q11EdgeS004G019082P07LogY ^ 2)) = N3.frac (74896505875196474121) (3607828250679608800009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3607828250679608800009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3607828250679608800009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74896505875196474121 : Int) * 3607828250679608800009 = (74896505875196474121 : Int) * 3607828250679608800009 := rfl
  have hBridge19 : (q11EdgeS004G019082P07LogP0 * (q11EdgeS004G019082P07LogY ^ 2)) = q11EdgeS004G019082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P07LogY ^ 2) 0 q11EdgeS004G019082P07LogP0 q11EdgeS004G019082P07LogP1 q11EdgeS004G019082P07LogP0_exact hBridge19
theorem q11EdgeS004G019082P07LogP2_exact : (q11EdgeS004G019082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G019082P07LogP2 := by
  have hBridge1 : q11EdgeS004G019082P07LogP2 = N3.frac (5609486592313339965940562523830222722641) (13016424686401886155704009029549672958400081) := rfl
  have hBridge2 : q11EdgeS004G019082P07LogP1 = N3.frac (74896505875196474121) (3607828250679608800009) := rfl
  have hBridge3 : q11EdgeS004G019082P07LogY = N3.frac (-8654276739) (60065199997) := rfl
  have hInt4 : (60065199997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60065199997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3607828250679608800009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8654276739 : Int) * (-8654276739 : Int) * (3607828250679608800009 : Int) = (74896505875196474121 : Int) * 60065199997 * 60065199997 := rfl
  have hBridge8 : (q11EdgeS004G019082P07LogY * q11EdgeS004G019082P07LogY) = N3.frac (74896505875196474121) (3607828250679608800009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P07LogY ^ 2) = (q11EdgeS004G019082P07LogY * q11EdgeS004G019082P07LogY) := pow_two q11EdgeS004G019082P07LogY
  have hBridge10 : (q11EdgeS004G019082P07LogY ^ 2) = N3.frac (74896505875196474121) (3607828250679608800009) := hBridge9.trans hBridge8
  have hInt11 : (3607828250679608800009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3607828250679608800009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13016424686401886155704009029549672958400081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74896505875196474121 : Int) * (74896505875196474121 : Int) * (13016424686401886155704009029549672958400081 : Int) = (5609486592313339965940562523830222722641 : Int) * 3607828250679608800009 * 3607828250679608800009 := rfl
  have hBridge15 : (q11EdgeS004G019082P07LogP1 * (q11EdgeS004G019082P07LogY ^ 2)) = N3.frac (5609486592313339965940562523830222722641) (13016424686401886155704009029549672958400081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13016424686401886155704009029549672958400081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13016424686401886155704009029549672958400081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5609486592313339965940562523830222722641 : Int) * 13016424686401886155704009029549672958400081 = (5609486592313339965940562523830222722641 : Int) * 13016424686401886155704009029549672958400081 := rfl
  have hBridge19 : (q11EdgeS004G019082P07LogP1 * (q11EdgeS004G019082P07LogY ^ 2)) = q11EdgeS004G019082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P07LogY ^ 2) 1 q11EdgeS004G019082P07LogP1 q11EdgeS004G019082P07LogP2 q11EdgeS004G019082P07LogP1_exact hBridge19
theorem q11EdgeS004G019082P07LogP3_exact : (q11EdgeS004G019082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G019082P07LogP3 := by
  have hBridge1 : q11EdgeS004G019082P07LogP3 = N3.frac (420130945518031915547425689793237445608955236578540117273561) (46961024706444192487365932405256626584739640895004926024938400729) := rfl
  have hBridge2 : q11EdgeS004G019082P07LogP2 = N3.frac (5609486592313339965940562523830222722641) (13016424686401886155704009029549672958400081) := rfl
  have hBridge3 : q11EdgeS004G019082P07LogY = N3.frac (-8654276739) (60065199997) := rfl
  have hInt4 : (60065199997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60065199997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3607828250679608800009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8654276739 : Int) * (-8654276739 : Int) * (3607828250679608800009 : Int) = (74896505875196474121 : Int) * 60065199997 * 60065199997 := rfl
  have hBridge8 : (q11EdgeS004G019082P07LogY * q11EdgeS004G019082P07LogY) = N3.frac (74896505875196474121) (3607828250679608800009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P07LogY ^ 2) = (q11EdgeS004G019082P07LogY * q11EdgeS004G019082P07LogY) := pow_two q11EdgeS004G019082P07LogY
  have hBridge10 : (q11EdgeS004G019082P07LogY ^ 2) = N3.frac (74896505875196474121) (3607828250679608800009) := hBridge9.trans hBridge8
  have hInt11 : (13016424686401886155704009029549672958400081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3607828250679608800009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46961024706444192487365932405256626584739640895004926024938400729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5609486592313339965940562523830222722641 : Int) * (74896505875196474121 : Int) * (46961024706444192487365932405256626584739640895004926024938400729 : Int) = (420130945518031915547425689793237445608955236578540117273561 : Int) * 13016424686401886155704009029549672958400081 * 3607828250679608800009 := rfl
  have hBridge15 : (q11EdgeS004G019082P07LogP2 * (q11EdgeS004G019082P07LogY ^ 2)) = N3.frac (420130945518031915547425689793237445608955236578540117273561) (46961024706444192487365932405256626584739640895004926024938400729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46961024706444192487365932405256626584739640895004926024938400729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46961024706444192487365932405256626584739640895004926024938400729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (420130945518031915547425689793237445608955236578540117273561 : Int) * 46961024706444192487365932405256626584739640895004926024938400729 = (420130945518031915547425689793237445608955236578540117273561 : Int) * 46961024706444192487365932405256626584739640895004926024938400729 := rfl
  have hBridge19 : (q11EdgeS004G019082P07LogP2 * (q11EdgeS004G019082P07LogY ^ 2)) = q11EdgeS004G019082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P07LogY ^ 2) 2 q11EdgeS004G019082P07LogP2 q11EdgeS004G019082P07LogP3 q11EdgeS004G019082P07LogP2_exact hBridge19
theorem q11EdgeS004G019082P07LogP4_exact : (q11EdgeS004G019082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G019082P07LogP4 := by
  have hBridge1 : q11EdgeS004G019082P07LogP4 = N3.frac (31466339829343127139460826226982262576536053827886949582137566135675434814014881) (169427311616772440352296118164941080107328558392804371302280847197858995177579260806561) := rfl
  have hBridge2 : q11EdgeS004G019082P07LogP3 = N3.frac (420130945518031915547425689793237445608955236578540117273561) (46961024706444192487365932405256626584739640895004926024938400729) := rfl
  have hBridge3 : q11EdgeS004G019082P07LogY = N3.frac (-8654276739) (60065199997) := rfl
  have hInt4 : (60065199997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60065199997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3607828250679608800009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8654276739 : Int) * (-8654276739 : Int) * (3607828250679608800009 : Int) = (74896505875196474121 : Int) * 60065199997 * 60065199997 := rfl
  have hBridge8 : (q11EdgeS004G019082P07LogY * q11EdgeS004G019082P07LogY) = N3.frac (74896505875196474121) (3607828250679608800009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P07LogY ^ 2) = (q11EdgeS004G019082P07LogY * q11EdgeS004G019082P07LogY) := pow_two q11EdgeS004G019082P07LogY
  have hBridge10 : (q11EdgeS004G019082P07LogY ^ 2) = N3.frac (74896505875196474121) (3607828250679608800009) := hBridge9.trans hBridge8
  have hInt11 : (46961024706444192487365932405256626584739640895004926024938400729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3607828250679608800009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (169427311616772440352296118164941080107328558392804371302280847197858995177579260806561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (420130945518031915547425689793237445608955236578540117273561 : Int) * (74896505875196474121 : Int) * (169427311616772440352296118164941080107328558392804371302280847197858995177579260806561 : Int) = (31466339829343127139460826226982262576536053827886949582137566135675434814014881 : Int) * 46961024706444192487365932405256626584739640895004926024938400729 * 3607828250679608800009 := rfl
  have hBridge15 : (q11EdgeS004G019082P07LogP3 * (q11EdgeS004G019082P07LogY ^ 2)) = N3.frac (31466339829343127139460826226982262576536053827886949582137566135675434814014881) (169427311616772440352296118164941080107328558392804371302280847197858995177579260806561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (169427311616772440352296118164941080107328558392804371302280847197858995177579260806561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (169427311616772440352296118164941080107328558392804371302280847197858995177579260806561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31466339829343127139460826226982262576536053827886949582137566135675434814014881 : Int) * 169427311616772440352296118164941080107328558392804371302280847197858995177579260806561 = (31466339829343127139460826226982262576536053827886949582137566135675434814014881 : Int) * 169427311616772440352296118164941080107328558392804371302280847197858995177579260806561 := rfl
  have hBridge19 : (q11EdgeS004G019082P07LogP3 * (q11EdgeS004G019082P07LogY ^ 2)) = q11EdgeS004G019082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P07LogY ^ 2) 3 q11EdgeS004G019082P07LogP3 q11EdgeS004G019082P07LogP4 q11EdgeS004G019082P07LogP3_exact hBridge19
theorem q11EdgeS004G019082P07LogP5_exact : (q11EdgeS004G019082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G019082P07LogP5 := by
  have hBridge1 : q11EdgeS004G019082P07LogP5 = N3.frac (2356718905899326340650557196753647922831205279191967274615037790845338046248631264950302247225394601) (611264641287689076061079511346259082470637479587264110003887794395401785487125065658649720446482166684059049) := rfl
  have hBridge2 : q11EdgeS004G019082P07LogP4 = N3.frac (31466339829343127139460826226982262576536053827886949582137566135675434814014881) (169427311616772440352296118164941080107328558392804371302280847197858995177579260806561) := rfl
  have hBridge3 : q11EdgeS004G019082P07LogY = N3.frac (-8654276739) (60065199997) := rfl
  have hInt4 : (60065199997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60065199997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3607828250679608800009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8654276739 : Int) * (-8654276739 : Int) * (3607828250679608800009 : Int) = (74896505875196474121 : Int) * 60065199997 * 60065199997 := rfl
  have hBridge8 : (q11EdgeS004G019082P07LogY * q11EdgeS004G019082P07LogY) = N3.frac (74896505875196474121) (3607828250679608800009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P07LogY ^ 2) = (q11EdgeS004G019082P07LogY * q11EdgeS004G019082P07LogY) := pow_two q11EdgeS004G019082P07LogY
  have hBridge10 : (q11EdgeS004G019082P07LogY ^ 2) = N3.frac (74896505875196474121) (3607828250679608800009) := hBridge9.trans hBridge8
  have hInt11 : (169427311616772440352296118164941080107328558392804371302280847197858995177579260806561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3607828250679608800009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (611264641287689076061079511346259082470637479587264110003887794395401785487125065658649720446482166684059049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31466339829343127139460826226982262576536053827886949582137566135675434814014881 : Int) * (74896505875196474121 : Int) * (611264641287689076061079511346259082470637479587264110003887794395401785487125065658649720446482166684059049 : Int) = (2356718905899326340650557196753647922831205279191967274615037790845338046248631264950302247225394601 : Int) * 169427311616772440352296118164941080107328558392804371302280847197858995177579260806561 * 3607828250679608800009 := rfl
  have hBridge15 : (q11EdgeS004G019082P07LogP4 * (q11EdgeS004G019082P07LogY ^ 2)) = N3.frac (2356718905899326340650557196753647922831205279191967274615037790845338046248631264950302247225394601) (611264641287689076061079511346259082470637479587264110003887794395401785487125065658649720446482166684059049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (611264641287689076061079511346259082470637479587264110003887794395401785487125065658649720446482166684059049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (611264641287689076061079511346259082470637479587264110003887794395401785487125065658649720446482166684059049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2356718905899326340650557196753647922831205279191967274615037790845338046248631264950302247225394601 : Int) * 611264641287689076061079511346259082470637479587264110003887794395401785487125065658649720446482166684059049 = (2356718905899326340650557196753647922831205279191967274615037790845338046248631264950302247225394601 : Int) * 611264641287689076061079511346259082470637479587264110003887794395401785487125065658649720446482166684059049 := rfl
  have hBridge19 : (q11EdgeS004G019082P07LogP4 * (q11EdgeS004G019082P07LogY ^ 2)) = q11EdgeS004G019082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P07LogY ^ 2) 4 q11EdgeS004G019082P07LogP4 q11EdgeS004G019082P07LogP5 q11EdgeS004G019082P07LogP4_exact hBridge19
theorem q11EdgeS004G019082P07LogP6_exact : (q11EdgeS004G019082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G019082P07LogP6 := by
  have hBridge1 : q11EdgeS004G019082P07LogP6 = N3.frac (176510011381875501706557360265954587373401309855513929124612717625935637360559752885643551017576697925697714968109620721) (2205337841479261855183019596057797224651812929492817100762694788849017788054630546268702415673001245807854118655905938920187731441) := rfl
  have hBridge2 : q11EdgeS004G019082P07LogP5 = N3.frac (2356718905899326340650557196753647922831205279191967274615037790845338046248631264950302247225394601) (611264641287689076061079511346259082470637479587264110003887794395401785487125065658649720446482166684059049) := rfl
  have hBridge3 : q11EdgeS004G019082P07LogY = N3.frac (-8654276739) (60065199997) := rfl
  have hInt4 : (60065199997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60065199997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3607828250679608800009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8654276739 : Int) * (-8654276739 : Int) * (3607828250679608800009 : Int) = (74896505875196474121 : Int) * 60065199997 * 60065199997 := rfl
  have hBridge8 : (q11EdgeS004G019082P07LogY * q11EdgeS004G019082P07LogY) = N3.frac (74896505875196474121) (3607828250679608800009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P07LogY ^ 2) = (q11EdgeS004G019082P07LogY * q11EdgeS004G019082P07LogY) := pow_two q11EdgeS004G019082P07LogY
  have hBridge10 : (q11EdgeS004G019082P07LogY ^ 2) = N3.frac (74896505875196474121) (3607828250679608800009) := hBridge9.trans hBridge8
  have hInt11 : (611264641287689076061079511346259082470637479587264110003887794395401785487125065658649720446482166684059049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3607828250679608800009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2205337841479261855183019596057797224651812929492817100762694788849017788054630546268702415673001245807854118655905938920187731441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2356718905899326340650557196753647922831205279191967274615037790845338046248631264950302247225394601 : Int) * (74896505875196474121 : Int) * (2205337841479261855183019596057797224651812929492817100762694788849017788054630546268702415673001245807854118655905938920187731441 : Int) = (176510011381875501706557360265954587373401309855513929124612717625935637360559752885643551017576697925697714968109620721 : Int) * 611264641287689076061079511346259082470637479587264110003887794395401785487125065658649720446482166684059049 * 3607828250679608800009 := rfl
  have hBridge15 : (q11EdgeS004G019082P07LogP5 * (q11EdgeS004G019082P07LogY ^ 2)) = N3.frac (176510011381875501706557360265954587373401309855513929124612717625935637360559752885643551017576697925697714968109620721) (2205337841479261855183019596057797224651812929492817100762694788849017788054630546268702415673001245807854118655905938920187731441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2205337841479261855183019596057797224651812929492817100762694788849017788054630546268702415673001245807854118655905938920187731441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2205337841479261855183019596057797224651812929492817100762694788849017788054630546268702415673001245807854118655905938920187731441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (176510011381875501706557360265954587373401309855513929124612717625935637360559752885643551017576697925697714968109620721 : Int) * 2205337841479261855183019596057797224651812929492817100762694788849017788054630546268702415673001245807854118655905938920187731441 = (176510011381875501706557360265954587373401309855513929124612717625935637360559752885643551017576697925697714968109620721 : Int) * 2205337841479261855183019596057797224651812929492817100762694788849017788054630546268702415673001245807854118655905938920187731441 := rfl
  have hBridge19 : (q11EdgeS004G019082P07LogP5 * (q11EdgeS004G019082P07LogY ^ 2)) = q11EdgeS004G019082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P07LogY ^ 2) 5 q11EdgeS004G019082P07LogP5 q11EdgeS004G019082P07LogP6 q11EdgeS004G019082P07LogP5_exact hBridge19
def q11EdgeS004G019082P07LogPositive : QI := ⟨((221532451575 : Rat) / 549755813888), ((110766225801 : Rat) / 274877906944)⟩
theorem q11EdgeS004G019082P07LogPositive_exact : logPos q11EdgeS004G019082P07LogArgument q11EdgeS004G019082P07LogK = q11EdgeS004G019082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G019082P07LogArgument q11EdgeS004G019082P07LogK q11EdgeS004G019082P07LogDown q11EdgeS004G019082P07LogUp q11EdgeS004G019082P07LogY q11EdgeS004G019082P07LogH0 q11EdgeS004G019082P07LogP6 q11EdgeS004G019082P07LogPositive
    q11EdgeS004G019082P07LogDown_exact q11EdgeS004G019082P07LogUp_exact q11EdgeS004G019082P07LogY_exact q11EdgeS004G019082P07LogH0_exact q11EdgeS004G019082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082P07LogDown = N3.frac (25705461629) (34359738368) := rfl
  have hBridge5 : q11EdgeS004G019082P07LogUp = N3.frac (822574772129) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G019082P07LogY = N3.frac (-8654276739) (60065199997) := rfl
  have hBridge7 : q11EdgeS004G019082P07LogH0 = N3.frac (236985964088904779139603406682510264332980524203972310687557994907394907133197183669882798958295279724607306988) (235336886895760294283515611868309746751195429641096682351496800842229687412543150278580142371895634173362733865) := rfl
  have hBridge8 : q11EdgeS004G019082P07LogP6 = N3.frac (176510011381875501706557360265954587373401309855513929124612717625935637360559752885643551017576697925697714968109620721) (2205337841479261855183019596057797224651812929492817100762694788849017788054630546268702415673001245807854118655905938920187731441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt11 : (0 : Int) * 34359738368 < (25705461629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25705461628 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G019082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (60065199997 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60065199996 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-8654276739 : Int) * 1 < (0 : Int) * 60065199997 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8654276738 rfl
  have hBridge16 : q11EdgeS004G019082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G019082P07LogY) = N3.frac (8654276739) (60065199997) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-8654276739) (60065199997))
  have hInt18 : (60065199997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (235336886895760294283515611868309746751195429641096682351496800842229687412543150278580142371895634173362733865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14135557178065210567510941047141851764954974480224814155855835594894204217845197767875342516760645218634180379627909798405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-8654276739 : Int) * (236985964088904779139603406682510264332980524203972310687557994907394907133197183669882798958295279724607306988 : Int) * (14135557178065210567510941047141851764954974480224814155855835594894204217845197767875342516760645218634180379627909798405 : Int) = (-2050942116484097958093802196137605738745654701158464059783414252040548203889893561334577361880988270414167342775680552132 : Int) * 60065199997 * 235336886895760294283515611868309746751195429641096682351496800842229687412543150278580142371895634173362733865 := rfl
  have hBridge22 : (q11EdgeS004G019082P07LogY * q11EdgeS004G019082P07LogH0) = N3.frac (-2050942116484097958093802196137605738745654701158464059783414252040548203889893561334577361880988270414167342775680552132) (14135557178065210567510941047141851764954974480224814155855835594894204217845197767875342516760645218634180379627909798405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (14135557178065210567510941047141851764954974480224814155855835594894204217845197767875342516760645218634180379627909798405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14135557178065210567510941047141851764954974480224814155855835594894204217845197767875342516760645218634180379627909798405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2050942116484097958093802196137605738745654701158464059783414252040548203889893561334577361880988270414167342775680552132 : Int) * (14135557178065210567510941047141851764954974480224814155855835594894204217845197767875342516760645218634180379627909798405 : Int) = (-4101884232968195916187604392275211477491309402316928119566828504081096407779787122669154723761976540828334685551361104264 : Int) * 1 * 14135557178065210567510941047141851764954974480224814155855835594894204217845197767875342516760645218634180379627909798405 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G019082P07LogY * q11EdgeS004G019082P07LogH0)) = N3.frac (-4101884232968195916187604392275211477491309402316928119566828504081096407779787122669154723761976540828334685551361104264) (14135557178065210567510941047141851764954974480224814155855835594894204217845197767875342516760645218634180379627909798405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (60065199997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2205337841479261855183019596057797224651812929492817100762694788849017788054630546268702415673001245807854118655905938920187731441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (132464058509404145659501323075581743069982682298616518932252963728885938876511941323574972699075847182678915470467159046461142309789390005677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8654276739 : Int) * (176510011381875501706557360265954587373401309855513929124612717625935637360559752885643551017576697925697714968109620721 : Int) * (132464058509404145659501323075581743069982682298616518932252963728885938876511941323574972699075847182678915470467159046461142309789390005677 : Int) = (1527566485702790400613014166718893639135970063194705647713630474533710089520631625417813110616773797006795284993963217407862708819 : Int) * 60065199997 * 2205337841479261855183019596057797224651812929492817100762694788849017788054630546268702415673001245807854118655905938920187731441 := rfl
  have hBridge32 : ((-q11EdgeS004G019082P07LogY) * q11EdgeS004G019082P07LogP6) = N3.frac (1527566485702790400613014166718893639135970063194705647713630474533710089520631625417813110616773797006795284993963217407862708819) (132464058509404145659501323075581743069982682298616518932252963728885938876511941323574972699075847182678915470467159046461142309789390005677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (60065199997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (60065199997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3607828250679608800009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-8654276739 : Int) * (-8654276739 : Int) * (3607828250679608800009 : Int) = (74896505875196474121 : Int) * 60065199997 * 60065199997 := rfl
  have hBridge37 : (q11EdgeS004G019082P07LogY * q11EdgeS004G019082P07LogY) = N3.frac (74896505875196474121) (3607828250679608800009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G019082P07LogY ^ 2) = (q11EdgeS004G019082P07LogY * q11EdgeS004G019082P07LogY) := pow_two q11EdgeS004G019082P07LogY
  have hBridge39 : (q11EdgeS004G019082P07LogY ^ 2) = N3.frac (74896505875196474121) (3607828250679608800009) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3607828250679608800009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3607828250679608800009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3607828250679608800009 - (74896505875196474121 : Int) * 1) * (3607828250679608800009 : Int) = (3532931744804412325888 : Int) * 1 * 3607828250679608800009 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G019082P07LogY ^ 2)) = N3.frac (3532931744804412325888) (3607828250679608800009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (132464058509404145659501323075581743069982682298616518932252963728885938876511941323574972699075847182678915470467159046461142309789390005677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3607828250679608800009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (129714178402297296995672489613267535340184112480028298953134991369068567399871629673383003595648014921523642676141612345316069613648912318464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3532931744804412325888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1527566485702790400613014166718893639135970063194705647713630474533710089520631625417813110616773797006795284993963217407862708819 : Int) * 3607828250679608800009 * (129714178402297296995672489613267535340184112480028298953134991369068567399871629673383003595648014921523642676141612345316069613648912318464 : Int) = (1527566485702790400613014166718893639135970063194705647713630474533710089520631625417813110616773797006795284993963217407862708819 : Int) * 132464058509404145659501323075581743069982682298616518932252963728885938876511941323574972699075847182678915470467159046461142309789390005677 * (3532931744804412325888 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G019082P07LogY) * q11EdgeS004G019082P07LogP6) / ((1 : Rat) - (q11EdgeS004G019082P07LogY ^ 2))) = N3.frac (1527566485702790400613014166718893639135970063194705647713630474533710089520631625417813110616773797006795284993963217407862708819) (129714178402297296995672489613267535340184112480028298953134991369068567399871629673383003595648014921523642676141612345316069613648912318464) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (129714178402297296995672489613267535340184112480028298953134991369068567399871629673383003595648014921523642676141612345316069613648912318464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (64857089201148648497836244806633767670092056240014149476567495684534283699935814836691501797824007460761821338070806172658034806824456159232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1527566485702790400613014166718893639135970063194705647713630474533710089520631625417813110616773797006795284993963217407862708819 : Int) * (64857089201148648497836244806633767670092056240014149476567495684534283699935814836691501797824007460761821338070806172658034806824456159232 : Int) = (1527566485702790400613014166718893639135970063194705647713630474533710089520631625417813110616773797006795284993963217407862708819 : Int) * 1 * 129714178402297296995672489613267535340184112480028298953134991369068567399871629673383003595648014921523642676141612345316069613648912318464 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G019082P07LogY) * q11EdgeS004G019082P07LogP6) / ((1 : Rat) - (q11EdgeS004G019082P07LogY ^ 2)))) = N3.frac (1527566485702790400613014166718893639135970063194705647713630474533710089520631625417813110616773797006795284993963217407862708819) (64857089201148648497836244806633767670092056240014149476567495684534283699935814836691501797824007460761821338070806172658034806824456159232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G019082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G019082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G019082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G019082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((822574772129 : Int) * 34359738368 - (25705461629 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge71 : (q11EdgeS004G019082P07LogUp - q11EdgeS004G019082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (822574772128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (25705461629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 34359738368 * (822574772128 : Int) = (1 : Int) * 1099511627776 * (25705461629 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G019082P07LogUp - q11EdgeS004G019082P07LogDown) / q11EdgeS004G019082P07LogDown) = N3.frac (1) (822574772128) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (14135557178065210567510941047141851764954974480224814155855835594894204217845197767875342516760645218634180379627909798405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (64857089201148648497836244806633767670092056240014149476567495684534283699935814836691501797824007460761821338070806172658034806824456159232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (24969979342442229671666954250554000552985441652405447548478485838545699224475288712126228192162242872393301215157260376473343400627415621304320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4101884232968195916187604392275211477491309402316928119566828504081096407779787122669154723761976540828334685551361104264 : Int) * 64857089201148648497836244806633767670092056240014149476567495684534283699935814836691501797824007460761821338070806172658034806824456159232 - (1527566485702790400613014166718893639135970063194705647713630474533710089520631625417813110616773797006795284993963217407862708819 : Int) * 14135557178065210567510941047141851764954974480224814155855835594894204217845197767875342516760645218634180379627909798405) * (24969979342442229671666954250554000552985441652405447548478485838545699224475288712126228192162242872393301215157260376473343400627415621304320 : Int) = (-7245838510671131562533380476063338940230322089260848303234101292493848597390012858863232671128880019253482589719853727822303263692617300088531 : Int) * 14135557178065210567510941047141851764954974480224814155855835594894204217845197767875342516760645218634180379627909798405 * 64857089201148648497836244806633767670092056240014149476567495684534283699935814836691501797824007460761821338070806172658034806824456159232 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G019082P07LogY * q11EdgeS004G019082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G019082P07LogY) * q11EdgeS004G019082P07LogP6) / ((1 : Rat) - (q11EdgeS004G019082P07LogY ^ 2))))) = N3.frac (-7245838510671131562533380476063338940230322089260848303234101292493848597390012858863232671128880019253482589719853727822303263692617300088531) (24969979342442229671666954250554000552985441652405447548478485838545699224475288712126228192162242872393301215157260376473343400627415621304320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G019082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (24969979342442229671666954250554000552985441652405447548478485838545699224475288712126228192162242872393301215157260376473343400627415621304320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2381322798008177725950904297881507926271957555046601061675880988936014101455239173138258761612152373542146798625684774062475528776876032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7245838510671131562533380476063338940230322089260848303234101292493848597390012858863232671128880019253482589719853727822303263692617300088531 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 24969979342442229671666954250554000552985441652405447548478485838545699224475288712126228192162242872393301215157260376473343400627415621304320) * (2381322798008177725950904297881507926271957555046601061675880988936014101455239173138258761612152373542146798625684774062475528776876032000000000000000000000 : Int) = (959590174597051339753609395584689235381166511198725710943626646712607191239866709630615871590309621357199632444757886399769526619175552961666065389815021469 : Int) * 24969979342442229671666954250554000552985441652405447548478485838545699224475288712126228192162242872393301215157260376473343400627415621304320 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G019082P07LogY * q11EdgeS004G019082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G019082P07LogY) * q11EdgeS004G019082P07LogP6) / ((1 : Rat) - (q11EdgeS004G019082P07LogY ^ 2))))) + ((q11EdgeS004G019082P07LogK : Rat) * L2.lo)) = N3.frac (959590174597051339753609395584689235381166511198725710943626646712607191239866709630615871590309621357199632444757886399769526619175552961666065389815021469) (2381322798008177725950904297881507926271957555046601061675880988936014101455239173138258761612152373542146798625684774062475528776876032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (14135557178065210567510941047141851764954974480224814155855835594894204217845197767875342516760645218634180379627909798405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (64857089201148648497836244806633767670092056240014149476567495684534283699935814836691501797824007460761821338070806172658034806824456159232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (24969979342442229671666954250554000552985441652405447548478485838545699224475288712126228192162242872393301215157260376473343400627415621304320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4101884232968195916187604392275211477491309402316928119566828504081096407779787122669154723761976540828334685551361104264 : Int) * 64857089201148648497836244806633767670092056240014149476567495684534283699935814836691501797824007460761821338070806172658034806824456159232 + (1527566485702790400613014166718893639135970063194705647713630474533710089520631625417813110616773797006795284993963217407862708819 : Int) * 14135557178065210567510941047141851764954974480224814155855835594894204217845197767875342516760645218634180379627909798405) * (24969979342442229671666954250554000552985441652405447548478485838545699224475288712126228192162242872393301215157260376473343400627415621304320 : Int) = (-7245838509494905368542231867591318031856773987126151354574177943754353131999056089932346319557163924078566766024621358376951586288563014297901 : Int) * 14135557178065210567510941047141851764954974480224814155855835594894204217845197767875342516760645218634180379627909798405 * 64857089201148648497836244806633767670092056240014149476567495684534283699935814836691501797824007460761821338070806172658034806824456159232 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G019082P07LogY * q11EdgeS004G019082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G019082P07LogY) * q11EdgeS004G019082P07LogP6) / ((1 : Rat) - (q11EdgeS004G019082P07LogY ^ 2))))) = N3.frac (-7245838509494905368542231867591318031856773987126151354574177943754353131999056089932346319557163924078566766024621358376951586288563014297901) (24969979342442229671666954250554000552985441652405447548478485838545699224475288712126228192162242872393301215157260376473343400627415621304320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (24969979342442229671666954250554000552985441652405447548478485838545699224475288712126228192162242872393301215157260376473343400627415621304320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (822574772128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (24969979342442229671666954250554000552985441652405447548478485838545699224475288712126228192162242872393301215157260376473343400627415621304320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7245838509494905368542231867591318031856773987126151354574177943754353131999056089932346319557163924078566766024621358376951586288563014297901 : Int) * 822574772128 + (1 : Int) * 24969979342442229671666954250554000552985441652405447548478485838545699224475288712126228192162242872393301215157260376473343400627415621304320) * (24969979342442229671666954250554000552985441652405447548478485838545699224475288712126228192162242872393301215157260376473343400627415621304320 : Int) = (-7245838509464549490646967803619911485896944863324470607421637855990813801613644434084551127555325526321424114487675071117818217672069300316461 : Int) * 24969979342442229671666954250554000552985441652405447548478485838545699224475288712126228192162242872393301215157260376473343400627415621304320 * 822574772128 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G019082P07LogY * q11EdgeS004G019082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G019082P07LogY) * q11EdgeS004G019082P07LogP6) / ((1 : Rat) - (q11EdgeS004G019082P07LogY ^ 2))))) + ((q11EdgeS004G019082P07LogUp - q11EdgeS004G019082P07LogDown) / q11EdgeS004G019082P07LogDown)) = N3.frac (-7245838509464549490646967803619911485896944863324470607421637855990813801613644434084551127555325526321424114487675071117818217672069300316461) (24969979342442229671666954250554000552985441652405447548478485838545699224475288712126228192162242872393301215157260376473343400627415621304320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G019082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (24969979342442229671666954250554000552985441652405447548478485838545699224475288712126228192162242872393301215157260376473343400627415621304320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2381322798008177725950904297881507926271957555046601061675880988936014101455239173138258761612152373542146798625684774062475528776876032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7245838509464549490646967803619911485896944863324470607421637855990813801613644434084551127555325526321424114487675071117818217672069300316461 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 24969979342442229671666954250554000552985441652405447548478485838545699224475288712126228192162242872393301215157260376473343400627415621304320) * (2381322798008177725950904297881507926271957555046601061675880988936014101455239173138258761612152373542146798625684774062475528776876032000000000000000000000 : Int) = (959590174712119973015421858561704700545832132020385914530724661368239233488101163844447510193332175911584312565640006491863790386008406293093004724744241251 : Int) * 24969979342442229671666954250554000552985441652405447548478485838545699224475288712126228192162242872393301215157260376473343400627415621304320 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G019082P07LogY * q11EdgeS004G019082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G019082P07LogY) * q11EdgeS004G019082P07LogP6) / ((1 : Rat) - (q11EdgeS004G019082P07LogY ^ 2))))) + ((q11EdgeS004G019082P07LogUp - q11EdgeS004G019082P07LogDown) / q11EdgeS004G019082P07LogDown)) + ((q11EdgeS004G019082P07LogK : Rat) * L2.hi)) = N3.frac (959590174712119973015421858561704700545832132020385914530724661368239233488101163844447510193332175911584312565640006491863790386008406293093004724744241251) (2381322798008177725950904297881507926271957555046601061675880988936014101455239173138258761612152373542146798625684774062475528776876032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2381322798008177725950904297881507926271957555046601061675880988936014101455239173138258761612152373542146798625684774062475528776876032000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (443064903150 : Int) * 2381322798008177725950904297881507926271957555046601061675880988936014101455239173138258761612152373542146798625684774062475528776876032000000000000000000000 ≤ (959590174597051339753609395584689235381166511198725710943626646712607191239866709630615871590309621357199632444757886399769526619175552961666065389815021469 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 679686405908030914820108927408987854176746328458404245925902692729355264642892884315096319794888430153068551203532277519057214350052485696770226916576722944 rfl
  have hInt115 : (959590174597051339753609395584689235381166511198725710943626646712607191239866709630615871590309621357199632444757886399769526619175552961666065389815021469 : Int) * 1099511627776 < ((443064903150 : Int)+1) * 2381322798008177725950904297881507926271957555046601061675880988936014101455239173138258761612152373542146798625684774062475528776876032000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1701636392100146811130795370472520072095211226588196815749978296206658836812346288823162441817263943389078247422152496543418314426823546303229773083423277055 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G019082P07LogY * q11EdgeS004G019082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G019082P07LogY) * q11EdgeS004G019082P07LogP6) / ((1 : Rat) - (q11EdgeS004G019082P07LogY ^ 2))))) + ((q11EdgeS004G019082P07LogK : Rat) * L2.lo))) = N3.frac (443064903150) 1099511627776 := root129_rdn_cert (443064903150 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2381322798008177725950904297881507926271957555046601061675880988936014101455239173138258761612152373542146798625684774062475528776876032000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((443064903204 : Int)-1) * 2381322798008177725950904297881507926271957555046601061675880988936014101455239173138258761612152373542146798625684774062475528776876032000000000000000000000 < (959590174712119973015421858561704700545832132020385914530724661368239233488101163844447510193332175911584312565640006491863790386008406293093004724744241251 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 988878375129608987324190117216388390132204955798240263176101137580075302252184042406069586084074590207456535514718235310542075727521274662399523169056587775 rfl
  have hInt119 : (959590174712119973015421858561704700545832132020385914530724661368239233488101163844447510193332175911584312565640006491863790386008406293093004724744241251 : Int) * 1099511627776 ≤ (443064903204 : Int) * 2381322798008177725950904297881507926271957555046601061675880988936014101455239173138258761612152373542146798625684774062475528776876032000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1392444422878568738626714180665119536139752599248360798499779851355938799203055130732189175528077783334690263110966538751933453049354757337600476830943412224 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G019082P07LogY * q11EdgeS004G019082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G019082P07LogY) * q11EdgeS004G019082P07LogP6) / ((1 : Rat) - (q11EdgeS004G019082P07LogY ^ 2))))) + ((q11EdgeS004G019082P07LogUp - q11EdgeS004G019082P07LogDown) / q11EdgeS004G019082P07LogDown)) + ((q11EdgeS004G019082P07LogK : Rat) * L2.hi))) = N3.frac (443064903204) 1099511627776 := root129_rup_cert (443064903204 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G019082P07LogPositive.lo = N3.frac (221532451575) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G019082P07LogPositive.hi = N3.frac (110766225801) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (443064903150 : Int) * 549755813888 = (221532451575 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G019082P07LogY * q11EdgeS004G019082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G019082P07LogY) * q11EdgeS004G019082P07LogP6) / ((1 : Rat) - (q11EdgeS004G019082P07LogY ^ 2))))) + ((q11EdgeS004G019082P07LogK : Rat) * L2.lo))) = q11EdgeS004G019082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (443064903204 : Int) * 274877906944 = (110766225801 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G019082P07LogY * q11EdgeS004G019082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G019082P07LogY) * q11EdgeS004G019082P07LogP6) / ((1 : Rat) - (q11EdgeS004G019082P07LogY ^ 2))))) + ((q11EdgeS004G019082P07LogUp - q11EdgeS004G019082P07LogDown) / q11EdgeS004G019082P07LogDown)) + ((q11EdgeS004G019082P07LogK : Rat) * L2.hi))) = q11EdgeS004G019082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G019082P07LogValue : QI := ⟨((221532451575 : Rat) / 549755813888), ((110766225801 : Rat) / 274877906944)⟩
theorem q11EdgeS004G019082P07LogValue_exact : logI q11EdgeS004G019082P07LogArgument = q11EdgeS004G019082P07LogValue := by
  refine q11LogI082_exact q11EdgeS004G019082P07LogArgument q11EdgeS004G019082P07LogK q11EdgeS004G019082P07LogPositive q11EdgeS004G019082P07LogValue q11EdgeS004G019082P07LogK_exact q11EdgeS004G019082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082P07LogArgument = N3.frac (1228360770423039526933682846578449280409) (820956948806409979134715863805781640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (820956948806409979134715863805781640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 820956948806409979134715863805781640624 rfl
  have hInt7 : (0 : Int) * 820956948806409979134715863805781640625 < (1228360770423039526933682846578449280409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1228360770423039526933682846578449280408 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G019082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G019082P07LogPositive.lo = N3.frac (221532451575) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G019082P07LogPositive.hi = N3.frac (110766225801) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G019082P07LogValue.lo = N3.frac (221532451575) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G019082P07LogValue.hi = N3.frac (110766225801) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (221532451575 : Int) * 549755813888 = (221532451575 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G019082P07LogPositive.lo = q11EdgeS004G019082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (110766225801 : Int) * 274877906944 = (110766225801 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G019082P07LogPositive.hi = q11EdgeS004G019082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G019082P07AtanMagnitude : Rat := ((27377527991312953403 : Rat) / 21882224098750000000)
def q11EdgeS004G019082P07AtanReduced : Rat := ((21882224098750000000 : Rat) / 27377527991312953403)
def q11EdgeS004G019082P07AtanRatio : Rat := ((5396312421061139791 : Rat) / 175156784261501813612)
def q11EdgeS004G019082P07AtanDown : Rat := ((16937135147 : Rat) / 549755813888)
def q11EdgeS004G019082P07AtanUp : Rat := ((33874270295 : Rat) / 1099511627776)
def q11EdgeS004G019082P07AtanIndex : Nat := 3
theorem q11EdgeS004G019082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G019082P07AtanArgument = q11EdgeS004G019082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS004G019082P07AtanArgument = N3.frac (27377527991312953403) (21882224098750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (21882224098750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21882224098749999999 rfl
  have hInt5 : (0 : Int) * 21882224098750000000 ≤ (27377527991312953403 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27377527991312953403 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G019082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G019082P07AtanMagnitude = N3.frac (27377527991312953403) (21882224098750000000) := rfl
  have hInt8 : (21882224098750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21882224098750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (27377527991312953403 : Int) * 21882224098750000000 = (27377527991312953403 : Int) * 21882224098750000000 := rfl
  have hBridge11 : q11EdgeS004G019082P07AtanArgument = q11EdgeS004G019082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G019082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS004G019082P07AtanMagnitude = q11EdgeS004G019082P07AtanReduced := by
  have hBridge1 : q11EdgeS004G019082P07AtanMagnitude = N3.frac (27377527991312953403) (21882224098750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (21882224098750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21882224098749999999 rfl
  have hInt5 : (1 : Int) * 21882224098750000000 < (27377527991312953403 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5495303892562953402 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G019082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (21882224098750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27377527991312953403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (27377527991312953403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 21882224098750000000 * (27377527991312953403 : Int) = (21882224098750000000 : Int) * 1 * (27377527991312953403 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G019082P07AtanMagnitude) = N3.frac (21882224098750000000) (27377527991312953403) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G019082P07AtanReduced = N3.frac (21882224098750000000) (27377527991312953403) := rfl
  have hInt14 : (27377527991312953403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (27377527991312953403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (21882224098750000000 : Int) * 27377527991312953403 = (21882224098750000000 : Int) * 27377527991312953403 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G019082P07AtanMagnitude) = q11EdgeS004G019082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G019082P07AtanIndex_exact : atIdx q11EdgeS004G019082P07AtanReduced = q11EdgeS004G019082P07AtanIndex := by
  have hBridge1 : q11EdgeS004G019082P07AtanReduced = N3.frac (21882224098750000000) (27377527991312953403) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (27377527991312953403 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27377527991312953402 rfl
  have hInt12 : (1 : Int) * 27377527991312953403 ≤ (21882224098750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 147680264798687046597 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G019082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (27377527991312953403 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27377527991312953402 rfl
  have hInt24 : (3 : Int) * 27377527991312953403 ≤ (21882224098750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92925208816061139791 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G019082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (27377527991312953403 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27377527991312953402 rfl
  have hInt36 : (5 : Int) * 27377527991312953403 ≤ (21882224098750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38170152833435232985 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G019082P07AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G019082P07AtanIndex]
theorem q11EdgeS004G019082P07AtanRatio_exact : (q11EdgeS004G019082P07AtanReduced - (q11EdgeS004G019082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS004G019082P07AtanReduced * ((q11EdgeS004G019082P07AtanIndex : Rat) / 4)) = q11EdgeS004G019082P07AtanRatio := by
  have hBridge1 : q11EdgeS004G019082P07AtanReduced = N3.frac (21882224098750000000) (27377527991312953403) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G019082P07AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G019082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G019082P07AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G019082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (27377527991312953403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (109510111965251813612 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((21882224098750000000 : Int) * 4 - (3 : Int) * 27377527991312953403) * (109510111965251813612 : Int) = (5396312421061139791 : Int) * 27377527991312953403 * 4 := rfl
  have hBridge16 : (q11EdgeS004G019082P07AtanReduced - ((q11EdgeS004G019082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (5396312421061139791) (109510111965251813612) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (27377527991312953403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27377527991312953403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21882224098750000000 : Int) * (3 : Int) * (27377527991312953403 : Int) = (16411668074062500000 : Int) * 27377527991312953403 * 4 := rfl
  have hBridge22 : (q11EdgeS004G019082P07AtanReduced * ((q11EdgeS004G019082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (16411668074062500000) (27377527991312953403) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27377527991312953403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27377527991312953403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 27377527991312953403 + (16411668074062500000 : Int) * 1) * (27377527991312953403 : Int) = (43789196065375453403 : Int) * 1 * 27377527991312953403 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G019082P07AtanReduced * ((q11EdgeS004G019082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (43789196065375453403) (27377527991312953403) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (109510111965251813612 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (27377527991312953403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (175156784261501813612 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43789196065375453403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5396312421061139791 : Int) * 27377527991312953403 * (175156784261501813612 : Int) = (5396312421061139791 : Int) * 109510111965251813612 * (43789196065375453403 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G019082P07AtanReduced - ((q11EdgeS004G019082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G019082P07AtanReduced * ((q11EdgeS004G019082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (5396312421061139791) (175156784261501813612) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G019082P07AtanRatio = N3.frac (5396312421061139791) (175156784261501813612) := rfl
  have hInt35 : (175156784261501813612 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (175156784261501813612 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (5396312421061139791 : Int) * 175156784261501813612 = (5396312421061139791 : Int) * 175156784261501813612 := rfl
  have hBridge38 : ((q11EdgeS004G019082P07AtanReduced - ((q11EdgeS004G019082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G019082P07AtanReduced * ((q11EdgeS004G019082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G019082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G019082P07AtanDown_exact : rdn q11EdgeS004G019082P07AtanRatio = q11EdgeS004G019082P07AtanDown := by
  have hBridge1 : q11EdgeS004G019082P07AtanRatio = N3.frac (5396312421061139791) (175156784261501813612) := rfl
  have hInt2 : 0 < (175156784261501813612 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (33874270294 : Int) * 175156784261501813612 ≤ (5396312421061139791 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 166823704156197992888 rfl
  have hInt4 : (5396312421061139791 : Int) * 1099511627776 < ((33874270294 : Int)+1) * 175156784261501813612 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8333080105303820723 rfl
  have hBridge5 : (rdn q11EdgeS004G019082P07AtanRatio) = N3.frac (33874270294) 1099511627776 := root129_rdn_cert (33874270294 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G019082P07AtanDown = N3.frac (16937135147) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (33874270294 : Int) * 549755813888 = (16937135147 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G019082P07AtanRatio) = q11EdgeS004G019082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G019082P07AtanUp_exact : rup q11EdgeS004G019082P07AtanRatio = q11EdgeS004G019082P07AtanUp := by
  have hBridge1 : q11EdgeS004G019082P07AtanRatio = N3.frac (5396312421061139791) (175156784261501813612) := rfl
  have hInt2 : 0 < (175156784261501813612 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((33874270295 : Int)-1) * 175156784261501813612 < (5396312421061139791 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 166823704156197992887 rfl
  have hInt4 : (5396312421061139791 : Int) * 1099511627776 ≤ (33874270295 : Int) * 175156784261501813612 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8333080105303820724 rfl
  have hBridge5 : (rup q11EdgeS004G019082P07AtanRatio) = N3.frac (33874270295) 1099511627776 := root129_rup_cert (33874270295 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G019082P07AtanUp = N3.frac (33874270295) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (33874270295 : Int) * 1099511627776 = (33874270295 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G019082P07AtanRatio) = q11EdgeS004G019082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G019082P07AtanH0 : Rat := ((8735025942335783485412663537000084603564220047477760874273962420232768942861822180746411510309671074655721781883557973437 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G019082P07AtanH1 : Rat := ((9631488250089616170728586086276247549039209211656384989794509439187944348992853291995174769561947 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G019082P07AtanH2 : Rat := ((19118679711063375570076201508263609237413795753580887549597415983649746637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G019082P07AtanH3 : Rat := ((9036370658179990362395344127450816670727090303375 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G019082P07AtanH4 : Rat := ((3321964205017340546037503 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G019082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G019082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G019082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G019082P07AtanP1 : Rat := ((286866546987742711609 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G019082P07AtanP2 : Rat := ((82292415780670797007531529364700143368881 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G019082P07AtanP3 : Rat := ((23606941158280659008672741460127500064187425051395579288039529 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G019082P07AtanP4 : Rat := ((6772041695018796020895978780503680160938359789398531081493964471380356036039192161 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G019082P07AtanP5 : Rat := ((1942672217107062246560047427954636374435941456658957049107173369347914414037553722109548099303956497049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G019082P07AtanP6 : Rat := ((557287670850525382370478808134702960351959825058905170908822793511002876551548818001319544301686899798807818651352266541841 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G019082P07AtanH6_exact : hsum (-q11EdgeS004G019082P07AtanDown ^ 2) 6 0 = q11EdgeS004G019082P07AtanH6 := by
  have hBridge1 : q11EdgeS004G019082P07AtanDown = N3.frac (16937135147) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16937135147 : Int) * (16937135147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (286866546987742711609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G019082P07AtanDown * q11EdgeS004G019082P07AtanDown) = N3.frac (286866546987742711609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P07AtanDown ^ 2) = (q11EdgeS004G019082P07AtanDown * q11EdgeS004G019082P07AtanDown) := pow_two q11EdgeS004G019082P07AtanDown
  have hBridge8 : (q11EdgeS004G019082P07AtanDown ^ 2) = N3.frac (286866546987742711609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P07AtanDown ^ 2)) = N3.frac (-286866546987742711609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (286866546987742711609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G019082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G019082P07AtanH5_exact : hsum (-q11EdgeS004G019082P07AtanDown ^ 2) 5 1 = q11EdgeS004G019082P07AtanH5 := by
  have hBridge1 : q11EdgeS004G019082P07AtanDown = N3.frac (16937135147) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16937135147 : Int) * (16937135147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (286866546987742711609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G019082P07AtanDown * q11EdgeS004G019082P07AtanDown) = N3.frac (286866546987742711609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P07AtanDown ^ 2) = (q11EdgeS004G019082P07AtanDown * q11EdgeS004G019082P07AtanDown) := pow_two q11EdgeS004G019082P07AtanDown
  have hBridge8 : (q11EdgeS004G019082P07AtanDown ^ 2) = N3.frac (286866546987742711609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P07AtanDown ^ 2)) = N3.frac (-286866546987742711609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (286866546987742711609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-286866546987742711609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G019082P07AtanDown ^ 2)) * q11EdgeS004G019082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G019082P07AtanDown ^ 2)) * q11EdgeS004G019082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G019082P07AtanDown ^ 2)) * q11EdgeS004G019082P07AtanH6)) = q11EdgeS004G019082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082P07AtanDown ^ 2) 5 0 q11EdgeS004G019082P07AtanH6 q11EdgeS004G019082P07AtanH5 q11EdgeS004G019082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_aadee838eb392ead : q11EdgeS004G019082P07AtanH4 = N3.frac (3321964205017340546037503) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G019082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P07AtanH4_exact : hsum (-q11EdgeS004G019082P07AtanDown ^ 2) 4 2 = q11EdgeS004G019082P07AtanH4 := by
  have hBridge1 : q11EdgeS004G019082P07AtanDown = N3.frac (16937135147) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16937135147 : Int) * (16937135147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (286866546987742711609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G019082P07AtanDown * q11EdgeS004G019082P07AtanDown) = N3.frac (286866546987742711609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P07AtanDown ^ 2) = (q11EdgeS004G019082P07AtanDown * q11EdgeS004G019082P07AtanDown) := pow_two q11EdgeS004G019082P07AtanDown
  have hBridge8 : (q11EdgeS004G019082P07AtanDown ^ 2) = N3.frac (286866546987742711609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P07AtanDown ^ 2)) = N3.frac (-286866546987742711609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (286866546987742711609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P07AtanH4 = N3.frac (3321964205017340546037503) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_aadee838eb392ead
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-286866546987742711609 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-286866546987742711609 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G019082P07AtanDown ^ 2)) * q11EdgeS004G019082P07AtanH5) = N3.frac (-286866546987742711609) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-286866546987742711609 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3321964205017340546037503 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G019082P07AtanDown ^ 2)) * q11EdgeS004G019082P07AtanH5)) = N3.frac (3321964205017340546037503) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3321964205017340546037503 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3321964205017340546037503 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G019082P07AtanDown ^ 2)) * q11EdgeS004G019082P07AtanH5)) = q11EdgeS004G019082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082P07AtanDown ^ 2) 4 1 q11EdgeS004G019082P07AtanH5 q11EdgeS004G019082P07AtanH4 q11EdgeS004G019082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_de31a53257a0e281 : q11EdgeS004G019082P07AtanH3 = N3.frac (9036370658179990362395344127450816670727090303375) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G019082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P07AtanH3_exact : hsum (-q11EdgeS004G019082P07AtanDown ^ 2) 3 3 = q11EdgeS004G019082P07AtanH3 := by
  have hBridge1 : q11EdgeS004G019082P07AtanDown = N3.frac (16937135147) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16937135147 : Int) * (16937135147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (286866546987742711609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G019082P07AtanDown * q11EdgeS004G019082P07AtanDown) = N3.frac (286866546987742711609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P07AtanDown ^ 2) = (q11EdgeS004G019082P07AtanDown * q11EdgeS004G019082P07AtanDown) := pow_two q11EdgeS004G019082P07AtanDown
  have hBridge8 : (q11EdgeS004G019082P07AtanDown ^ 2) = N3.frac (286866546987742711609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P07AtanDown ^ 2)) = N3.frac (-286866546987742711609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (286866546987742711609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P07AtanH3 = N3.frac (9036370658179990362395344127450816670727090303375) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_de31a53257a0e281
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082P07AtanH4 = N3.frac (3321964205017340546037503) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_aadee838eb392ead
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-286866546987742711609 : Int) * (3321964205017340546037503 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-952960400710206284279396425883501913427472327 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082P07AtanDown ^ 2)) * q11EdgeS004G019082P07AtanH4) = N3.frac (-952960400710206284279396425883501913427472327) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-952960400710206284279396425883501913427472327 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9036370658179990362395344127450816670727090303375 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G019082P07AtanDown ^ 2)) * q11EdgeS004G019082P07AtanH4)) = N3.frac (9036370658179990362395344127450816670727090303375) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9036370658179990362395344127450816670727090303375 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9036370658179990362395344127450816670727090303375 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G019082P07AtanDown ^ 2)) * q11EdgeS004G019082P07AtanH4)) = q11EdgeS004G019082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082P07AtanDown ^ 2) 3 2 q11EdgeS004G019082P07AtanH4 q11EdgeS004G019082P07AtanH3 q11EdgeS004G019082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_86a2f320abddb9a0 : q11EdgeS004G019082P07AtanH2 = N3.frac (19118679711063375570076201508263609237413795753580887549597415983649746637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G019082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P07AtanH2_exact : hsum (-q11EdgeS004G019082P07AtanDown ^ 2) 2 4 = q11EdgeS004G019082P07AtanH2 := by
  have hBridge1 : q11EdgeS004G019082P07AtanDown = N3.frac (16937135147) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16937135147 : Int) * (16937135147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (286866546987742711609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G019082P07AtanDown * q11EdgeS004G019082P07AtanDown) = N3.frac (286866546987742711609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P07AtanDown ^ 2) = (q11EdgeS004G019082P07AtanDown * q11EdgeS004G019082P07AtanDown) := pow_two q11EdgeS004G019082P07AtanDown
  have hBridge8 : (q11EdgeS004G019082P07AtanDown ^ 2) = N3.frac (286866546987742711609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P07AtanDown ^ 2)) = N3.frac (-286866546987742711609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (286866546987742711609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P07AtanH2 = N3.frac (19118679711063375570076201508263609237413795753580887549597415983649746637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_86a2f320abddb9a0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082P07AtanH3 = N3.frac (9036370658179990362395344127450816670727090303375) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_de31a53257a0e281
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-286866546987742711609 : Int) * (9036370658179990362395344127450816670727090303375 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-2592232448013449738588348393661063356135663455084796262620232944380375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082P07AtanDown ^ 2)) * q11EdgeS004G019082P07AtanH3) = N3.frac (-2592232448013449738588348393661063356135663455084796262620232944380375) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-2592232448013449738588348393661063356135663455084796262620232944380375 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19118679711063375570076201508263609237413795753580887549597415983649746637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G019082P07AtanDown ^ 2)) * q11EdgeS004G019082P07AtanH3)) = N3.frac (19118679711063375570076201508263609237413795753580887549597415983649746637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19118679711063375570076201508263609237413795753580887549597415983649746637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19118679711063375570076201508263609237413795753580887549597415983649746637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G019082P07AtanDown ^ 2)) * q11EdgeS004G019082P07AtanH3)) = q11EdgeS004G019082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082P07AtanDown ^ 2) 2 3 q11EdgeS004G019082P07AtanH3 q11EdgeS004G019082P07AtanH2 q11EdgeS004G019082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_188f0f8acdfb7ba0 : q11EdgeS004G019082P07AtanH1 = N3.frac (9631488250089616170728586086276247549039209211656384989794509439187944348992853291995174769561947) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G019082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P07AtanH1_exact : hsum (-q11EdgeS004G019082P07AtanDown ^ 2) 1 5 = q11EdgeS004G019082P07AtanH1 := by
  have hBridge1 : q11EdgeS004G019082P07AtanDown = N3.frac (16937135147) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16937135147 : Int) * (16937135147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (286866546987742711609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G019082P07AtanDown * q11EdgeS004G019082P07AtanDown) = N3.frac (286866546987742711609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P07AtanDown ^ 2) = (q11EdgeS004G019082P07AtanDown * q11EdgeS004G019082P07AtanDown) := pow_two q11EdgeS004G019082P07AtanDown
  have hBridge8 : (q11EdgeS004G019082P07AtanDown ^ 2) = N3.frac (286866546987742711609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P07AtanDown ^ 2)) = N3.frac (-286866546987742711609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (286866546987742711609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P07AtanH1 = N3.frac (9631488250089616170728586086276247549039209211656384989794509439187944348992853291995174769561947) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_188f0f8acdfb7ba0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082P07AtanH2 = N3.frac (19118679711063375570076201508263609237413795753580887549597415983649746637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_86a2f320abddb9a0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-286866546987742711609 : Int) * (19118679711063375570076201508263609237413795753580887549597415983649746637 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-5484509631677365077078252105911405515961582569919499614994689853711054431521064553736208608933 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082P07AtanDown ^ 2)) * q11EdgeS004G019082P07AtanH2) = N3.frac (-5484509631677365077078252105911405515961582569919499614994689853711054431521064553736208608933) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-5484509631677365077078252105911405515961582569919499614994689853711054431521064553736208608933 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9631488250089616170728586086276247549039209211656384989794509439187944348992853291995174769561947 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G019082P07AtanDown ^ 2)) * q11EdgeS004G019082P07AtanH2)) = N3.frac (9631488250089616170728586086276247549039209211656384989794509439187944348992853291995174769561947) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9631488250089616170728586086276247549039209211656384989794509439187944348992853291995174769561947 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9631488250089616170728586086276247549039209211656384989794509439187944348992853291995174769561947 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G019082P07AtanDown ^ 2)) * q11EdgeS004G019082P07AtanH2)) = q11EdgeS004G019082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082P07AtanDown ^ 2) 1 4 q11EdgeS004G019082P07AtanH2 q11EdgeS004G019082P07AtanH1 q11EdgeS004G019082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_182df4270554ca55 : q11EdgeS004G019082P07AtanH0 = N3.frac (8735025942335783485412663537000084603564220047477760874273962420232768942861822180746411510309671074655721781883557973437) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G019082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P07AtanH0_exact : hsum (-q11EdgeS004G019082P07AtanDown ^ 2) 0 6 = q11EdgeS004G019082P07AtanH0 := by
  have hBridge1 : q11EdgeS004G019082P07AtanDown = N3.frac (16937135147) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16937135147 : Int) * (16937135147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (286866546987742711609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G019082P07AtanDown * q11EdgeS004G019082P07AtanDown) = N3.frac (286866546987742711609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P07AtanDown ^ 2) = (q11EdgeS004G019082P07AtanDown * q11EdgeS004G019082P07AtanDown) := pow_two q11EdgeS004G019082P07AtanDown
  have hBridge8 : (q11EdgeS004G019082P07AtanDown ^ 2) = N3.frac (286866546987742711609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P07AtanDown ^ 2)) = N3.frac (-286866546987742711609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (286866546987742711609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P07AtanH0 = N3.frac (8735025942335783485412663537000084603564220047477760874273962420232768942861822180746411510309671074655721781883557973437) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_182df4270554ca55
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082P07AtanH1 = N3.frac (9631488250089616170728586086276247549039209211656384989794509439187944348992853291995174769561947) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_188f0f8acdfb7ba0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-286866546987742711609 : Int) * (9631488250089616170728586086276247549039209211656384989794509439187944348992853291995174769561947 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-2762951776656224702336395607763193850262933140656578810251125092762317185399244440816174373607817849556041246881542723 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082P07AtanDown ^ 2)) * q11EdgeS004G019082P07AtanH1) = N3.frac (-2762951776656224702336395607763193850262933140656578810251125092762317185399244440816174373607817849556041246881542723) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-2762951776656224702336395607763193850262933140656578810251125092762317185399244440816174373607817849556041246881542723 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8735025942335783485412663537000084603564220047477760874273962420232768942861822180746411510309671074655721781883557973437 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G019082P07AtanDown ^ 2)) * q11EdgeS004G019082P07AtanH1)) = N3.frac (8735025942335783485412663537000084603564220047477760874273962420232768942861822180746411510309671074655721781883557973437) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8735025942335783485412663537000084603564220047477760874273962420232768942861822180746411510309671074655721781883557973437 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8735025942335783485412663537000084603564220047477760874273962420232768942861822180746411510309671074655721781883557973437 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G019082P07AtanDown ^ 2)) * q11EdgeS004G019082P07AtanH1)) = q11EdgeS004G019082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082P07AtanDown ^ 2) 0 5 q11EdgeS004G019082P07AtanH1 q11EdgeS004G019082P07AtanH0 q11EdgeS004G019082P07AtanH1_exact hBridge33
theorem q11EdgeS004G019082P07AtanP0_exact : (q11EdgeS004G019082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G019082P07AtanP0 := by
  have hBridge1 : q11EdgeS004G019082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G019082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_53aadbb7bfef13af : q11EdgeS004G019082P07AtanP1 = N3.frac (286866546987742711609) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G019082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P07AtanP1_exact : (q11EdgeS004G019082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G019082P07AtanP1 := by
  have hBridge1 : q11EdgeS004G019082P07AtanP1 = N3.frac (286866546987742711609) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_53aadbb7bfef13af
  have hBridge2 : q11EdgeS004G019082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G019082P07AtanDown = N3.frac (16937135147) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16937135147 : Int) * (16937135147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (286866546987742711609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G019082P07AtanDown * q11EdgeS004G019082P07AtanDown) = N3.frac (286866546987742711609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P07AtanDown ^ 2) = (q11EdgeS004G019082P07AtanDown * q11EdgeS004G019082P07AtanDown) := pow_two q11EdgeS004G019082P07AtanDown
  have hBridge10 : (q11EdgeS004G019082P07AtanDown ^ 2) = N3.frac (286866546987742711609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (286866546987742711609 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (286866546987742711609 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P07AtanP0 * (q11EdgeS004G019082P07AtanDown ^ 2)) = N3.frac (286866546987742711609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (286866546987742711609 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (286866546987742711609 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082P07AtanP0 * (q11EdgeS004G019082P07AtanDown ^ 2)) = q11EdgeS004G019082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P07AtanDown ^ 2) 0 q11EdgeS004G019082P07AtanP0 q11EdgeS004G019082P07AtanP1 q11EdgeS004G019082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7e4eb84d92e2099c : q11EdgeS004G019082P07AtanP2 = N3.frac (82292415780670797007531529364700143368881) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G019082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P07AtanP2_exact : (q11EdgeS004G019082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G019082P07AtanP2 := by
  have hBridge1 : q11EdgeS004G019082P07AtanP2 = N3.frac (82292415780670797007531529364700143368881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7e4eb84d92e2099c
  have hBridge2 : q11EdgeS004G019082P07AtanP1 = N3.frac (286866546987742711609) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_53aadbb7bfef13af
  have hBridge3 : q11EdgeS004G019082P07AtanDown = N3.frac (16937135147) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16937135147 : Int) * (16937135147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (286866546987742711609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G019082P07AtanDown * q11EdgeS004G019082P07AtanDown) = N3.frac (286866546987742711609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P07AtanDown ^ 2) = (q11EdgeS004G019082P07AtanDown * q11EdgeS004G019082P07AtanDown) := pow_two q11EdgeS004G019082P07AtanDown
  have hBridge10 : (q11EdgeS004G019082P07AtanDown ^ 2) = N3.frac (286866546987742711609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (286866546987742711609 : Int) * (286866546987742711609 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (82292415780670797007531529364700143368881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P07AtanP1 * (q11EdgeS004G019082P07AtanDown ^ 2)) = N3.frac (82292415780670797007531529364700143368881) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (82292415780670797007531529364700143368881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (82292415780670797007531529364700143368881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082P07AtanP1 * (q11EdgeS004G019082P07AtanDown ^ 2)) = q11EdgeS004G019082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P07AtanDown ^ 2) 1 q11EdgeS004G019082P07AtanP1 q11EdgeS004G019082P07AtanP2 q11EdgeS004G019082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b3e63a32b414ee2b : q11EdgeS004G019082P07AtanP3 = N3.frac (23606941158280659008672741460127500064187425051395579288039529) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G019082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P07AtanP3_exact : (q11EdgeS004G019082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G019082P07AtanP3 := by
  have hBridge1 : q11EdgeS004G019082P07AtanP3 = N3.frac (23606941158280659008672741460127500064187425051395579288039529) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b3e63a32b414ee2b
  have hBridge2 : q11EdgeS004G019082P07AtanP2 = N3.frac (82292415780670797007531529364700143368881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7e4eb84d92e2099c
  have hBridge3 : q11EdgeS004G019082P07AtanDown = N3.frac (16937135147) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16937135147 : Int) * (16937135147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (286866546987742711609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G019082P07AtanDown * q11EdgeS004G019082P07AtanDown) = N3.frac (286866546987742711609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P07AtanDown ^ 2) = (q11EdgeS004G019082P07AtanDown * q11EdgeS004G019082P07AtanDown) := pow_two q11EdgeS004G019082P07AtanDown
  have hBridge10 : (q11EdgeS004G019082P07AtanDown ^ 2) = N3.frac (286866546987742711609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (82292415780670797007531529364700143368881 : Int) * (286866546987742711609 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (23606941158280659008672741460127500064187425051395579288039529 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P07AtanP2 * (q11EdgeS004G019082P07AtanDown ^ 2)) = N3.frac (23606941158280659008672741460127500064187425051395579288039529) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23606941158280659008672741460127500064187425051395579288039529 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (23606941158280659008672741460127500064187425051395579288039529 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082P07AtanP2 * (q11EdgeS004G019082P07AtanDown ^ 2)) = q11EdgeS004G019082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P07AtanDown ^ 2) 2 q11EdgeS004G019082P07AtanP2 q11EdgeS004G019082P07AtanP3 q11EdgeS004G019082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_73681851b1d6da3d : q11EdgeS004G019082P07AtanP4 = N3.frac (6772041695018796020895978780503680160938359789398531081493964471380356036039192161) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G019082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P07AtanP4_exact : (q11EdgeS004G019082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G019082P07AtanP4 := by
  have hBridge1 : q11EdgeS004G019082P07AtanP4 = N3.frac (6772041695018796020895978780503680160938359789398531081493964471380356036039192161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_73681851b1d6da3d
  have hBridge2 : q11EdgeS004G019082P07AtanP3 = N3.frac (23606941158280659008672741460127500064187425051395579288039529) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b3e63a32b414ee2b
  have hBridge3 : q11EdgeS004G019082P07AtanDown = N3.frac (16937135147) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16937135147 : Int) * (16937135147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (286866546987742711609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G019082P07AtanDown * q11EdgeS004G019082P07AtanDown) = N3.frac (286866546987742711609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P07AtanDown ^ 2) = (q11EdgeS004G019082P07AtanDown * q11EdgeS004G019082P07AtanDown) := pow_two q11EdgeS004G019082P07AtanDown
  have hBridge10 : (q11EdgeS004G019082P07AtanDown ^ 2) = N3.frac (286866546987742711609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23606941158280659008672741460127500064187425051395579288039529 : Int) * (286866546987742711609 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (6772041695018796020895978780503680160938359789398531081493964471380356036039192161 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P07AtanP3 * (q11EdgeS004G019082P07AtanDown ^ 2)) = N3.frac (6772041695018796020895978780503680160938359789398531081493964471380356036039192161) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6772041695018796020895978780503680160938359789398531081493964471380356036039192161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (6772041695018796020895978780503680160938359789398531081493964471380356036039192161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082P07AtanP3 * (q11EdgeS004G019082P07AtanDown ^ 2)) = q11EdgeS004G019082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P07AtanDown ^ 2) 3 q11EdgeS004G019082P07AtanP3 q11EdgeS004G019082P07AtanP4 q11EdgeS004G019082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e962afcbbf97366f : q11EdgeS004G019082P07AtanP5 = N3.frac (1942672217107062246560047427954636374435941456658957049107173369347914414037553722109548099303956497049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G019082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P07AtanP5_exact : (q11EdgeS004G019082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G019082P07AtanP5 := by
  have hBridge1 : q11EdgeS004G019082P07AtanP5 = N3.frac (1942672217107062246560047427954636374435941456658957049107173369347914414037553722109548099303956497049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e962afcbbf97366f
  have hBridge2 : q11EdgeS004G019082P07AtanP4 = N3.frac (6772041695018796020895978780503680160938359789398531081493964471380356036039192161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_73681851b1d6da3d
  have hBridge3 : q11EdgeS004G019082P07AtanDown = N3.frac (16937135147) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16937135147 : Int) * (16937135147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (286866546987742711609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G019082P07AtanDown * q11EdgeS004G019082P07AtanDown) = N3.frac (286866546987742711609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P07AtanDown ^ 2) = (q11EdgeS004G019082P07AtanDown * q11EdgeS004G019082P07AtanDown) := pow_two q11EdgeS004G019082P07AtanDown
  have hBridge10 : (q11EdgeS004G019082P07AtanDown ^ 2) = N3.frac (286866546987742711609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6772041695018796020895978780503680160938359789398531081493964471380356036039192161 : Int) * (286866546987742711609 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1942672217107062246560047427954636374435941456658957049107173369347914414037553722109548099303956497049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P07AtanP4 * (q11EdgeS004G019082P07AtanDown ^ 2)) = N3.frac (1942672217107062246560047427954636374435941456658957049107173369347914414037553722109548099303956497049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1942672217107062246560047427954636374435941456658957049107173369347914414037553722109548099303956497049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1942672217107062246560047427954636374435941456658957049107173369347914414037553722109548099303956497049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082P07AtanP4 * (q11EdgeS004G019082P07AtanDown ^ 2)) = q11EdgeS004G019082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P07AtanDown ^ 2) 4 q11EdgeS004G019082P07AtanP4 q11EdgeS004G019082P07AtanP5 q11EdgeS004G019082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ee7b6ca28fc75dc9 : q11EdgeS004G019082P07AtanP6 = N3.frac (557287670850525382370478808134702960351959825058905170908822793511002876551548818001319544301686899798807818651352266541841) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G019082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P07AtanP6_exact : (q11EdgeS004G019082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G019082P07AtanP6 := by
  have hBridge1 : q11EdgeS004G019082P07AtanP6 = N3.frac (557287670850525382370478808134702960351959825058905170908822793511002876551548818001319544301686899798807818651352266541841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ee7b6ca28fc75dc9
  have hBridge2 : q11EdgeS004G019082P07AtanP5 = N3.frac (1942672217107062246560047427954636374435941456658957049107173369347914414037553722109548099303956497049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e962afcbbf97366f
  have hBridge3 : q11EdgeS004G019082P07AtanDown = N3.frac (16937135147) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16937135147 : Int) * (16937135147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (286866546987742711609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G019082P07AtanDown * q11EdgeS004G019082P07AtanDown) = N3.frac (286866546987742711609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P07AtanDown ^ 2) = (q11EdgeS004G019082P07AtanDown * q11EdgeS004G019082P07AtanDown) := pow_two q11EdgeS004G019082P07AtanDown
  have hBridge10 : (q11EdgeS004G019082P07AtanDown ^ 2) = N3.frac (286866546987742711609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1942672217107062246560047427954636374435941456658957049107173369347914414037553722109548099303956497049 : Int) * (286866546987742711609 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (557287670850525382370478808134702960351959825058905170908822793511002876551548818001319544301686899798807818651352266541841 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P07AtanP5 * (q11EdgeS004G019082P07AtanDown ^ 2)) = N3.frac (557287670850525382370478808134702960351959825058905170908822793511002876551548818001319544301686899798807818651352266541841) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (557287670850525382370478808134702960351959825058905170908822793511002876551548818001319544301686899798807818651352266541841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (557287670850525382370478808134702960351959825058905170908822793511002876551548818001319544301686899798807818651352266541841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082P07AtanP5 * (q11EdgeS004G019082P07AtanDown ^ 2)) = q11EdgeS004G019082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P07AtanDown ^ 2) 5 q11EdgeS004G019082P07AtanP5 q11EdgeS004G019082P07AtanP6 q11EdgeS004G019082P07AtanP5_exact hBridge19
def q11EdgeS004G019082P07AtanSeries : QI := ⟨((581282389989919615124468218766624625685769790797043325364332644593367172282629867311822708442692865661663646474992572602416489786268020164693796487171304653 : Rat) / (45045 * 2 ^ 507)), ((581282390007085040415585533809502406688482885650911478777713288430695936099991644432013086321479099689532526456935717392378975323761192290225293278023881523 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G019082P07AtanShifted : QI := ⟨((1213689329832929452148791062294143374602838221468211411436785275474933362862419283717172223596398587100503012523309692248499145682521385785711607068129021404456250720399677 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1213689329834566474673623873618669306910192227613712438687195858005977562334653338202369704968921365648689566797818373540374678018314737233823484631601252414306863312260803 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G019082P07AtanPositive : QI := ⟨((1613626707575162154473467023337556090664201426430712189961215070542925898869533875250829263256162539562086412938247678023374005509484590818801487533757017134458385678479677 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1613626707576799177007299461122816990655560811598039340491142171687496090373156776151791536307094044021205395271156039049066779708469222991926194157355554756252796092927683 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G019082P07AtanValue : QI := ⟨((985708315567 : Rat) / 1099511627776), ((985708315569 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_daf31bb21fd8f6f3 : q11EdgeS004G019082P07AtanSeries.lo = N3.frac (581282389989919615124468218766624625685769790797043325364332644593367172282629867311822708442692865661663646474992572602416489786268020164693796487171304653) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G019082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2a76485ccf779372 : q11EdgeS004G019082P07AtanSeries.hi = N3.frac (581282390007085040415585533809502406688482885650911478777713288430695936099991644432013086321479099689532526456935717392378975323761192290225293278023881523) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G019082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P07AtanSeries_exact : atser q11EdgeS004G019082P07AtanRatio = q11EdgeS004G019082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G019082P07AtanRatio q11EdgeS004G019082P07AtanDown q11EdgeS004G019082P07AtanUp q11EdgeS004G019082P07AtanH0 q11EdgeS004G019082P07AtanP6 q11EdgeS004G019082P07AtanSeries
    q11EdgeS004G019082P07AtanDown_exact q11EdgeS004G019082P07AtanUp_exact q11EdgeS004G019082P07AtanH0_exact q11EdgeS004G019082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082P07AtanDown = N3.frac (16937135147) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G019082P07AtanUp = N3.frac (33874270295) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G019082P07AtanH0 = N3.frac (8735025942335783485412663537000084603564220047477760874273962420232768942861822180746411510309671074655721781883557973437) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_182df4270554ca55
  have hBridge7 : q11EdgeS004G019082P07AtanP6 = N3.frac (557287670850525382370478808134702960351959825058905170908822793511002876551548818001319544301686899798807818651352266541841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ee7b6ca28fc75dc9
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (16937135147 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16937135147 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G019082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (16937135147 : Int) * (8735025942335783485412663537000084603564220047477760874273962420232768942861822180746411510309671074655721781883557973437 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (147946314897892193746564985391409467881001112837777592404526977014681614783275003221984233085391282812560686316593477613311905090239 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G019082P07AtanDown * q11EdgeS004G019082P07AtanH0) = N3.frac (147946314897892193746564985391409467881001112837777592404526977014681614783275003221984233085391282812560686316593477613311905090239) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (16937135147 : Int) * (557287670850525382370478808134702960351959825058905170908822793511002876551548818001319544301686899798807818651352266541841 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (9438856596952200837162650796476947020182126243337154115539864468369930351659339642656455546170124761971855133978220612723927347185627 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G019082P07AtanDown * q11EdgeS004G019082P07AtanP6) = N3.frac (9438856596952200837162650796476947020182126243337154115539864468369930351659339642656455546170124761971855133978220612723927347185627) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (9438856596952200837162650796476947020182126243337154115539864468369930351659339642656455546170124761971855133978220612723927347185627 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (9438856596952200837162650796476947020182126243337154115539864468369930351659339642656455546170124761971855133978220612723927347185627 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G019082P07AtanDown * q11EdgeS004G019082P07AtanP6) / (13 : Rat)) = N3.frac (9438856596952200837162650796476947020182126243337154115539864468369930351659339642656455546170124761971855133978220612723927347185627) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((147946314897892193746564985391409467881001112837777592404526977014681614783275003221984233085391282812560686316593477613311905090239 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (9438856596952200837162650796476947020182126243337154115539864468369930351659339642656455546170124761971855133978220612723927347185627 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (581282389989919615124468218766624625685769790797043325364332644593367172282629867311822708442692865661663646474992572602416489786268020164693796487171304653 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G019082P07AtanDown * q11EdgeS004G019082P07AtanH0) - ((q11EdgeS004G019082P07AtanDown * q11EdgeS004G019082P07AtanP6) / (13 : Rat))) = N3.frac (581282389989919615124468218766624625685769790797043325364332644593367172282629867311822708442692865661663646474992572602416489786268020164693796487171304653) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((147946314897892193746564985391409467881001112837777592404526977014681614783275003221984233085391282812560686316593477613311905090239 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (9438856596952200837162650796476947020182126243337154115539864468369930351659339642656455546170124761971855133978220612723927347185627 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (581282389989919615189879494983503377487306960816628568214194779459693650303321128077626325779692089385272883409951537202881445864737089010870613003167699763 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G019082P07AtanDown * q11EdgeS004G019082P07AtanH0) + ((q11EdgeS004G019082P07AtanDown * q11EdgeS004G019082P07AtanP6) / (13 : Rat))) = N3.frac (581282389989919615189879494983503377487306960816628568214194779459693650303321128077626325779692089385272883409951537202881445864737089010870613003167699763) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((33874270295 : Int) * 549755813888 - (16937135147 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G019082P07AtanUp - q11EdgeS004G019082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((581282389989919615189879494983503377487306960816628568214194779459693650303321128077626325779692089385272883409951537202881445864737089010870613003167699763 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (581282390007085040415585533809502406688482885650911478777713288430695936099991644432013086321479099689532526456935717392378975323761192290225293278023881523 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G019082P07AtanDown * q11EdgeS004G019082P07AtanH0) + ((q11EdgeS004G019082P07AtanDown * q11EdgeS004G019082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G019082P07AtanUp - q11EdgeS004G019082P07AtanDown)) = N3.frac (581282390007085040415585533809502406688482885650911478777713288430695936099991644432013086321479099689532526456935717392378975323761192290225293278023881523) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G019082P07AtanSeries.lo = N3.frac (581282389989919615124468218766624625685769790797043325364332644593367172282629867311822708442692865661663646474992572602416489786268020164693796487171304653) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_daf31bb21fd8f6f3
  have hBridge52 : q11EdgeS004G019082P07AtanSeries.hi = N3.frac (581282390007085040415585533809502406688482885650911478777713288430695936099991644432013086321479099689532526456935717392378975323761192290225293278023881523) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2a76485ccf779372
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (581282389989919615124468218766624625685769790797043325364332644593367172282629867311822708442692865661663646474992572602416489786268020164693796487171304653 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (581282389989919615124468218766624625685769790797043325364332644593367172282629867311822708442692865661663646474992572602416489786268020164693796487171304653 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G019082P07AtanDown * q11EdgeS004G019082P07AtanH0) - ((q11EdgeS004G019082P07AtanDown * q11EdgeS004G019082P07AtanP6) / (13 : Rat))) = q11EdgeS004G019082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (581282390007085040415585533809502406688482885650911478777713288430695936099991644432013086321479099689532526456935717392378975323761192290225293278023881523 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (581282390007085040415585533809502406688482885650911478777713288430695936099991644432013086321479099689532526456935717392378975323761192290225293278023881523 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G019082P07AtanDown * q11EdgeS004G019082P07AtanH0) + ((q11EdgeS004G019082P07AtanDown * q11EdgeS004G019082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G019082P07AtanUp - q11EdgeS004G019082P07AtanDown)) = q11EdgeS004G019082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_aef4c03ff8779106 : q11EdgeS004G019082P07AtanShifted.lo = N3.frac (1213689329832929452148791062294143374602838221468211411436785275474933362862419283717172223596398587100503012523309692248499145682521385785711607068129021404456250720399677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G019082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1f3f4e4ec77251e8 : q11EdgeS004G019082P07AtanShifted.hi = N3.frac (1213689329834566474673623873618669306910192227613712438687195858005977562334653338202369704968921365648689566797818373540374678018314737233823484631601252414306863312260803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G019082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P07AtanShifted_exact : atanS q11EdgeS004G019082P07AtanReduced = q11EdgeS004G019082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G019082P07AtanReduced q11EdgeS004G019082P07AtanRatio q11EdgeS004G019082P07AtanIndex q11EdgeS004G019082P07AtanSeries q11EdgeS004G019082P07AtanShifted
    q11EdgeS004G019082P07AtanIndex_exact q11EdgeS004G019082P07AtanRatio_exact q11EdgeS004G019082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G019082P07AtanSeries.lo = N3.frac (581282389989919615124468218766624625685769790797043325364332644593367172282629867311822708442692865661663646474992572602416489786268020164693796487171304653) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_daf31bb21fd8f6f3
  have hBridge9 : q11EdgeS004G019082P07AtanSeries.hi = N3.frac (581282390007085040415585533809502406688482885650911478777713288430695936099991644432013086321479099689532526456935717392378975323761192290225293278023881523) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2a76485ccf779372
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (581282389989919615124468218766624625685769790797043325364332644593367172282629867311822708442692865661663646474992572602416489786268020164693796487171304653 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1213689329832929452148791062294143374602838221468211411436785275474933362862419283717172223596398587100503012523309692248499145682521385785711607068129021404456250720399677 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G019082P07AtanSeries.lo) = N3.frac (1213689329832929452148791062294143374602838221468211411436785275474933362862419283717172223596398587100503012523309692248499145682521385785711607068129021404456250720399677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (581282390007085040415585533809502406688482885650911478777713288430695936099991644432013086321479099689532526456935717392378975323761192290225293278023881523 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1213689329834566474673623873618669306910192227613712438687195858005977562334653338202369704968921365648689566797818373540374678018314737233823484631601252414306863312260803 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G019082P07AtanSeries.hi) = N3.frac (1213689329834566474673623873618669306910192227613712438687195858005977562334653338202369704968921365648689566797818373540374678018314737233823484631601252414306863312260803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G019082P07AtanShifted.lo = N3.frac (1213689329832929452148791062294143374602838221468211411436785275474933362862419283717172223596398587100503012523309692248499145682521385785711607068129021404456250720399677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aef4c03ff8779106
  have hBridge21 : q11EdgeS004G019082P07AtanShifted.hi = N3.frac (1213689329834566474673623873618669306910192227613712438687195858005977562334653338202369704968921365648689566797818373540374678018314737233823484631601252414306863312260803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1f3f4e4ec77251e8
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1213689329832929452148791062294143374602838221468211411436785275474933362862419283717172223596398587100503012523309692248499145682521385785711607068129021404456250720399677 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1213689329832929452148791062294143374602838221468211411436785275474933362862419283717172223596398587100503012523309692248499145682521385785711607068129021404456250720399677 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G019082P07AtanSeries.lo) = q11EdgeS004G019082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1213689329834566474673623873618669306910192227613712438687195858005977562334653338202369704968921365648689566797818373540374678018314737233823484631601252414306863312260803 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1213689329834566474673623873618669306910192227613712438687195858005977562334653338202369704968921365648689566797818373540374678018314737233823484631601252414306863312260803 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G019082P07AtanSeries.hi) = q11EdgeS004G019082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G019082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_deb6b51f94feb5f7 : q11EdgeS004G019082P07AtanPositive.lo = N3.frac (1613626707575162154473467023337556090664201426430712189961215070542925898869533875250829263256162539562086412938247678023374005509484590818801487533757017134458385678479677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G019082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dc5bc31d375da776 : q11EdgeS004G019082P07AtanPositive.hi = N3.frac (1613626707576799177007299461122816990655560811598039340491142171687496090373156776151791536307094044021205395271156039049066779708469222991926194157355554756252796092927683) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G019082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P07AtanPositive_exact : atanP q11EdgeS004G019082P07AtanMagnitude = q11EdgeS004G019082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G019082P07AtanMagnitude q11EdgeS004G019082P07AtanReduced q11EdgeS004G019082P07AtanShifted q11EdgeS004G019082P07AtanPositive
    q11EdgeS004G019082P07AtanReduced_exact q11EdgeS004G019082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082P07AtanMagnitude = N3.frac (27377527991312953403) (21882224098750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (21882224098750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21882224098749999999 rfl
  have hInt7 : (1 : Int) * 21882224098750000000 < (27377527991312953403 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5495303892562953402 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G019082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G019082P07AtanShifted.lo = N3.frac (1213689329832929452148791062294143374602838221468211411436785275474933362862419283717172223596398587100503012523309692248499145682521385785711607068129021404456250720399677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aef4c03ff8779106
  have hBridge24 : q11EdgeS004G019082P07AtanShifted.hi = N3.frac (1213689329834566474673623873618669306910192227613712438687195858005977562334653338202369704968921365648689566797818373540374678018314737233823484631601252414306863312260803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1f3f4e4ec77251e8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (1213689329834566474673623873618669306910192227613712438687195858005977562334653338202369704968921365648689566797818373540374678018314737233823484631601252414306863312260803 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1613626707575162154473467023337556090664201426430712189961215070542925898869533875250829263256162539562086412938247678023374005509484590818801487533757017134458385678479677 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G019082P07AtanShifted.hi) = N3.frac (1613626707575162154473467023337556090664201426430712189961215070542925898869533875250829263256162539562086412938247678023374005509484590818801487533757017134458385678479677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (1213689329832929452148791062294143374602838221468211411436785275474933362862419283717172223596398587100503012523309692248499145682521385785711607068129021404456250720399677 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1613626707576799177007299461122816990655560811598039340491142171687496090373156776151791536307094044021205395271156039049066779708469222991926194157355554756252796092927683 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G019082P07AtanShifted.lo) = N3.frac (1613626707576799177007299461122816990655560811598039340491142171687496090373156776151791536307094044021205395271156039049066779708469222991926194157355554756252796092927683) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G019082P07AtanPositive.lo = N3.frac (1613626707575162154473467023337556090664201426430712189961215070542925898869533875250829263256162539562086412938247678023374005509484590818801487533757017134458385678479677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_deb6b51f94feb5f7
  have hBridge46 : q11EdgeS004G019082P07AtanPositive.hi = N3.frac (1613626707576799177007299461122816990655560811598039340491142171687496090373156776151791536307094044021205395271156039049066779708469222991926194157355554756252796092927683) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dc5bc31d375da776
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (1613626707575162154473467023337556090664201426430712189961215070542925898869533875250829263256162539562086412938247678023374005509484590818801487533757017134458385678479677 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1613626707575162154473467023337556090664201426430712189961215070542925898869533875250829263256162539562086412938247678023374005509484590818801487533757017134458385678479677 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G019082P07AtanShifted.hi) = q11EdgeS004G019082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (1613626707576799177007299461122816990655560811598039340491142171687496090373156776151791536307094044021205395271156039049066779708469222991926194157355554756252796092927683 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1613626707576799177007299461122816990655560811598039340491142171687496090373156776151791536307094044021205395271156039049066779708469222991926194157355554756252796092927683 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G019082P07AtanShifted.lo) = q11EdgeS004G019082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G019082P07AtanValue_exact : atanI q11EdgeS004G019082P07AtanArgument = q11EdgeS004G019082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G019082P07AtanArgument q11EdgeS004G019082P07AtanMagnitude q11EdgeS004G019082P07AtanPositive q11EdgeS004G019082P07AtanValue
    q11EdgeS004G019082P07AtanMagnitude_exact q11EdgeS004G019082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082P07AtanArgument = N3.frac (27377527991312953403) (21882224098750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (21882224098750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21882224098749999999 rfl
  have hInt7 : (0 : Int) * 21882224098750000000 ≤ (27377527991312953403 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27377527991312953403 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G019082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G019082P07AtanPositive.lo = N3.frac (1613626707575162154473467023337556090664201426430712189961215070542925898869533875250829263256162539562086412938247678023374005509484590818801487533757017134458385678479677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_deb6b51f94feb5f7
  have hBridge10 : q11EdgeS004G019082P07AtanPositive.hi = N3.frac (1613626707576799177007299461122816990655560811598039340491142171687496090373156776151791536307094044021205395271156039049066779708469222991926194157355554756252796092927683) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dc5bc31d375da776
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (985708315567 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (1613626707575162154473467023337556090664201426430712189961215070542925898869533875250829263256162539562086412938247678023374005509484590818801487533757017134458385678479677 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 140718208848630357808456317916452047831896096628430104519491270004353307454337176126776722491549306882814917766243508896703713150593148668191395578470697478395831204708352 rfl
  have hInt13 : (1613626707575162154473467023337556090664201426430712189961215070542925898869533875250829263256162539562086412938247678023374005509484590818801487533757017134458385678479677 : Int) * 1099511627776 < ((985708315567 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1659207083298363178992619486448772608071407626076768301758278013148605028227408006059708889188386639880633454872012636105862098874668173720568168938905302521604168795291647 rfl
  have hBridge14 : (rdn q11EdgeS004G019082P07AtanPositive.lo) = N3.frac (985708315567) 1099511627776 := root129_rdn_cert (985708315567 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((985708315569 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (1613626707576799177007299461122816990655560811598039340491142171687496090373156776151791536307094044021205395271156039049066779708469222991926194157355554756252796092927683 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 140718227581732521909841003897529312271017784203159680325085950887855742660757800934967331738128071836024508727726481500945348206298246234708866333442746286329696782123007 rfl
  have hInt17 : (1613626707576799177007299461122816990655560811598039340491142171687496090373156776151791536307094044021205395271156039049066779708469222991926194157355554756252796092927683 : Int) * 1099511627776 ≤ (985708315569 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1659207064565261014891234800467695343632285938502038725952683332265102593020987381251518279941807874927423863910529663501620463818963076154050698183933253713670303217876992 rfl
  have hBridge18 : (rup q11EdgeS004G019082P07AtanPositive.hi) = N3.frac (985708315569) 1099511627776 := root129_rup_cert (985708315569 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G019082P07AtanValue.lo = N3.frac (985708315567) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G019082P07AtanValue.hi = N3.frac (985708315569) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (985708315567 : Int) * 1099511627776 = (985708315567 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G019082P07AtanPositive.lo) = q11EdgeS004G019082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (985708315569 : Int) * 1099511627776 = (985708315569 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G019082P07AtanPositive.hi) = q11EdgeS004G019082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G019082P07 : EV := ⟨⟨((-86115433225 : Rat) / 1099511627776), ((-86115433197 : Rat) / 1099511627776)⟩, ⟨((221532451575 : Rat) / 1099511627776), ((110766225801 : Rat) / 549755813888)⟩, ⟨((985708315567 : Rat) / 1099511627776), ((985708315569 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G019082P07AtU_exact : edge q11EdgeS004G019082P07U q11EdgeS004G019082Y = q11EdgeS004G019082P07 := by
  refine q11Edge082_exact q11EdgeS004G019082P07U q11EdgeS004G019082Y q11EdgeS004G019082P07LogArgument q11EdgeS004G019082P07AtanArgument q11EdgeS004G019082P07LogValue q11EdgeS004G019082P07AtanValue q11EdgeS004G019082P07
    q11EdgeS004G019082P07LogArgument_exact q11EdgeS004G019082P07AtanArgument_exact q11EdgeS004G019082P07LogValue_exact q11EdgeS004G019082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082P07U = N3.frac (27377527991312953403) (28652346305432125625) := rfl
  have hBridge5 : q11EdgeS004G019082Y = N3.frac (35011558558000000) (45843754088691401) := rfl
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
  have hInt17 : 0 < (28652346305432125625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28652346305432125624 rfl
  have hInt18 : (0 : Int) * 28652346305432125625 ≤ (27377527991312953403 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27377527991312953403 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G019082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (45843754088691401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45843754088691400 rfl
  have hInt22 : (0 : Int) * 45843754088691401 ≤ (35011558558000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35011558558000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G019082P07LogValue.lo = N3.frac (221532451575) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G019082P07LogValue.hi = N3.frac (110766225801) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (221532451575 : Int) * (1099511627776 : Int) = (221532451575 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P07LogValue.lo) = N3.frac (221532451575) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (110766225801 : Int) * (549755813888 : Int) = (110766225801 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P07LogValue.hi) = N3.frac (110766225801) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G019082P07AtanValue.lo = N3.frac (985708315567) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G019082P07AtanValue.hi = N3.frac (985708315569) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((221532451575 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-877979176201 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P07LogValue.lo) - (1 : Rat)) = N3.frac (-877979176201) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (28652346305432125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (31503587925887336117027471360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (27377527991312953403 : Int) * (-877979176201 : Int) * (31503587925887336117027471360000 : Int) = (-24036899472232765113146239562003 : Int) * 28652346305432125625 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G019082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P07LogValue.lo) - (1 : Rat))) = N3.frac (-24036899472232765113146239562003) (31503587925887336117027471360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (393794849073591701462843392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (35011558558000000 : Int) * (985708315567 : Int) * (393794849073591701462843392 : Int) = (269618628215480964628015625 : Int) * 45843754088691401 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G019082Y * q11EdgeS004G019082P07AtanValue.lo) = N3.frac (269618628215480964628015625) (393794849073591701462843392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (31503587925887336117027471360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (393794849073591701462843392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (31503587925887336117027471360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-24036899472232765113146239562003 : Int) * 393794849073591701462843392 + (269618628215480964628015625 : Int) * 31503587925887336117027471360000) * (31503587925887336117027471360000 : Int) = (-2467409214994287942904989562003 : Int) * 31503587925887336117027471360000 * 393794849073591701462843392 := rfl
  have hBridge57 : ((q11EdgeS004G019082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082P07AtanValue.lo)) = N3.frac (-2467409214994287942904989562003) (31503587925887336117027471360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((110766225801 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-438989588087 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P07LogValue.hi) - (1 : Rat)) = N3.frac (-438989588087) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (28652346305432125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (15751793962943668058513735680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (27377527991312953403 : Int) * (-438989588087 : Int) * (15751793962943668058513735680000 : Int) = (-12018449735746785928690394910061 : Int) * 28652346305432125625 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G019082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P07LogValue.hi) - (1 : Rat))) = N3.frac (-12018449735746785928690394910061) (15751793962943668058513735680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (393794849073591701462843392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (35011558558000000 : Int) * (985708315569 : Int) * (393794849073591701462843392 : Int) = (269618628216028020230484375 : Int) * 45843754088691401 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G019082Y * q11EdgeS004G019082P07AtanValue.hi) = N3.frac (269618628216028020230484375) (393794849073591701462843392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (15751793962943668058513735680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (393794849073591701462843392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (15751793962943668058513735680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-12018449735746785928690394910061 : Int) * 393794849073591701462843392 + (269618628216028020230484375 : Int) * 15751793962943668058513735680000) * (15751793962943668058513735680000 : Int) = (-1233704607105665119471019910061 : Int) * 15751793962943668058513735680000 * 393794849073591701462843392 := rfl
  have hBridge77 : ((q11EdgeS004G019082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082P07AtanValue.hi)) = N3.frac (-1233704607105665119471019910061) (15751793962943668058513735680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (31503587925887336117027471360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-86115433225 : Int) * 31503587925887336117027471360000 ≤ (-2467409214994287942904989562003 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11795259613494371962472127004672 rfl
  have hInt80 : (-2467409214994287942904989562003 : Int) * 1099511627776 < ((-86115433225 : Int)+1) * 31503587925887336117027471360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19708328312392964154555344355327 rfl
  have hBridge81 : (rdn ((q11EdgeS004G019082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082P07AtanValue.lo))) = N3.frac (-86115433225) 1099511627776 := root129_rdn_cert (-86115433225 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (15751793962943668058513735680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-86115433197 : Int)-1) * 15751793962943668058513735680000 < (-1233704607105665119471019910061 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11034742589299346746393875185663 rfl
  have hInt84 : (-1233704607105665119471019910061 : Int) * 1099511627776 ≤ (-86115433197 : Int) * 15751793962943668058513735680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4717051373644321312119860494336 rfl
  have hBridge85 : (rup ((q11EdgeS004G019082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082P07AtanValue.hi))) = N3.frac (-86115433197) 1099511627776 := root129_rup_cert (-86115433197 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G019082P07.g.lo = N3.frac (-86115433225) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-86115433225 : Int) * 1099511627776 = (-86115433225 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G019082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082P07AtanValue.lo))) = q11EdgeS004G019082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G019082P07.g.hi = N3.frac (-86115433197) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-86115433197 : Int) * 1099511627776 = (-86115433197 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G019082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082P07AtanValue.hi))) = q11EdgeS004G019082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G019082P07.l.lo = N3.frac (221532451575) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (221532451575 : Int) * 1099511627776 = (221532451575 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P07LogValue.lo) = q11EdgeS004G019082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G019082P07.l.hi = N3.frac (110766225801) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (110766225801 : Int) * 549755813888 = (110766225801 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P07LogValue.hi) = q11EdgeS004G019082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G019082P07.a.lo = N3.frac (985708315567) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (985708315567 : Int) * 1099511627776 = (985708315567 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G019082P07AtanValue.lo = q11EdgeS004G019082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G019082P07.a.hi = N3.frac (985708315569) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (985708315569 : Int) * 1099511627776 = (985708315569 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G019082P07AtanValue.hi = q11EdgeS004G019082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G019082P07_exact : edge (q11EdgeS004G019082X - pinnedEdge 7) q11EdgeS004G019082Y = q11EdgeS004G019082P07 := by
  rw [q11EdgeS004G019082P07U_exact]
  exact q11EdgeS004G019082P07AtU_exact

end Li2Lean.P0.Q11Data
end
