/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G028.Coordinates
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
def q11EdgeS001G028082P07U : Rat := ((798670962256250547307 : Rat) / 626728385934558855625)
def q11EdgeS001G028082P07LogArgument : Rat := ((643540198875962745566494804163137044952249 : Rat) / 392788469736137350420009085877109594140625)
def q11EdgeS001G028082P07AtanArgument : Rat := ((18573743308284896449 : Rat) / 1750360068750000000)
theorem q11EdgeS001G028082P07U_exact : q11EdgeS001G028082X - pinnedEdge 7 = q11EdgeS001G028082P07U := by
  have hBridge1 : q11EdgeS001G028082X = N3.frac (12029923171461034079081) (5013827087476470845000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (626728385934558855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029923171461034079081 : Int) * 32 - (36 : Int) * 5013827087476470845000) * (626728385934558855625 : Int) = (798670962256250547307 : Int) * 5013827087476470845000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G028082X - pinnedEdge 7) = N3.frac (798670962256250547307) (626728385934558855625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G028082P07U = N3.frac (798670962256250547307) (626728385934558855625) := rfl
  have hInt9 : (626728385934558855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (626728385934558855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (798670962256250547307 : Int) * 626728385934558855625 = (798670962256250547307 : Int) * 626728385934558855625 := rfl
  have hBridge12 : (q11EdgeS001G028082X - pinnedEdge 7) = q11EdgeS001G028082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G028082P07LogArgument_exact : q11EdgeS001G028082P07U ^ 2 + q11EdgeS001G028082Y ^ 2 = q11EdgeS001G028082P07LogArgument := by
  have hBridge1 : q11EdgeS001G028082P07U = N3.frac (798670962256250547307) (626728385934558855625) := rfl
  have hInt2 : (626728385934558855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (626728385934558855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (392788469736137350420009085877109594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (798670962256250547307 : Int) * (798670962256250547307 : Int) * (392788469736137350420009085877109594140625 : Int) = (637875305951325186327080741663137044952249 : Int) * 626728385934558855625 * 626728385934558855625 := rfl
  have hBridge6 : (q11EdgeS001G028082P07U * q11EdgeS001G028082P07U) = N3.frac (637875305951325186327080741663137044952249) (392788469736137350420009085877109594140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P07U ^ 2) = (q11EdgeS001G028082P07U * q11EdgeS001G028082P07U) := pow_two q11EdgeS001G028082P07U
  have hBridge8 : (q11EdgeS001G028082P07U ^ 2) = N3.frac (637875305951325186327080741663137044952249) (392788469736137350420009085877109594140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082Y = N3.frac (120424772730000000) (1002765417495294169) := rfl
  have hInt10 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1005538482524511617075223259845400561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (120424772730000000 : Int) * (120424772730000000 : Int) * (1005538482524511617075223259845400561 : Int) = (14502125887072151652900000000000000 : Int) * 1002765417495294169 * 1002765417495294169 := rfl
  have hBridge14 : (q11EdgeS001G028082Y * q11EdgeS001G028082Y) = N3.frac (14502125887072151652900000000000000) (1005538482524511617075223259845400561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G028082Y ^ 2) = (q11EdgeS001G028082Y * q11EdgeS001G028082Y) := pow_two q11EdgeS001G028082Y
  have hBridge16 : (q11EdgeS001G028082Y ^ 2) = N3.frac (14502125887072151652900000000000000) (1005538482524511617075223259845400561) := hBridge15.trans hBridge14
  have hInt17 : (392788469736137350420009085877109594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1005538482524511617075223259845400561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (392788469736137350420009085877109594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((637875305951325186327080741663137044952249 : Int) * 1005538482524511617075223259845400561 + (14502125887072151652900000000000000 : Int) * 392788469736137350420009085877109594140625) * (392788469736137350420009085877109594140625 : Int) = (643540198875962745566494804163137044952249 : Int) * 392788469736137350420009085877109594140625 * 1005538482524511617075223259845400561 := rfl
  have hBridge21 : ((q11EdgeS001G028082P07U ^ 2) + (q11EdgeS001G028082Y ^ 2)) = N3.frac (643540198875962745566494804163137044952249) (392788469736137350420009085877109594140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G028082P07LogArgument = N3.frac (643540198875962745566494804163137044952249) (392788469736137350420009085877109594140625) := rfl
  have hInt23 : (392788469736137350420009085877109594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (392788469736137350420009085877109594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (643540198875962745566494804163137044952249 : Int) * 392788469736137350420009085877109594140625 = (643540198875962745566494804163137044952249 : Int) * 392788469736137350420009085877109594140625 := rfl
  have hBridge26 : ((q11EdgeS001G028082P07U ^ 2) + (q11EdgeS001G028082Y ^ 2)) = q11EdgeS001G028082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G028082P07AtanArgument_exact : q11EdgeS001G028082P07U / q11EdgeS001G028082Y = q11EdgeS001G028082P07AtanArgument := by
  have hBridge1 : q11EdgeS001G028082P07U = N3.frac (798670962256250547307) (626728385934558855625) := rfl
  have hBridge2 : q11EdgeS001G028082Y = N3.frac (120424772730000000) (1002765417495294169) := rfl
  have hInt3 : (626728385934558855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1750360068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (120424772730000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (798670962256250547307 : Int) * 1002765417495294169 * (1750360068750000000 : Int) = (18573743308284896449 : Int) * 626728385934558855625 * (120424772730000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G028082P07U / q11EdgeS001G028082Y) = N3.frac (18573743308284896449) (1750360068750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G028082P07AtanArgument = N3.frac (18573743308284896449) (1750360068750000000) := rfl
  have hInt10 : (1750360068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1750360068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18573743308284896449 : Int) * 1750360068750000000 = (18573743308284896449 : Int) * 1750360068750000000 := rfl
  have hBridge13 : (q11EdgeS001G028082P07U / q11EdgeS001G028082Y) = q11EdgeS001G028082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G028082P07LogK : Int := 1
def q11EdgeS001G028082P07LogDown : Rat := ((225178431307 : Rat) / 274877906944)
def q11EdgeS001G028082P07LogUp : Rat := ((900713725229 : Rat) / 1099511627776)
def q11EdgeS001G028082P07LogY : Rat := ((-49699475637 : Rat) / 500056338251)
theorem q11EdgeS001G028082P07LogK_exact : logRed q11EdgeS001G028082P07LogArgument = q11EdgeS001G028082P07LogK := by
  have hBridge1 : q11EdgeS001G028082P07LogArgument = N3.frac (643540198875962745566494804163137044952249) (392788469736137350420009085877109594140625) := rfl
  have hInt2 : (392788469736137350420009085877109594140625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (48185330162969270898869021121235491000874 : Int) * 643540198875962745566494804163137044952249 + (-78946301496100817967132205945542381230601 : Int) * 392788469736137350420009085877109594140625 = 1 := rfl
  have hBridge4 : q11EdgeS001G028082P07LogArgument.num = (643540198875962745566494804163137044952249 : Int) ∧ q11EdgeS001G028082P07LogArgument.den = (392788469736137350420009085877109594140625 : Nat) := N3.canonical hInt2 (48185330162969270898869021121235491000874) (-78946301496100817967132205945542381230601) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 643540198875962745566494804163137044952249 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (643540198875962745566494804163137044952249 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 643540198875962745566494804163137044952249 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 392788469736137350420009085877109594140625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (392788469736137350420009085877109594140625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 392788469736137350420009085877109594140625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (392788469736137350420009085877109594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (392788469736137350420009085877109594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (643540198875962745566494804163137044952249 : Int) * 1 * (392788469736137350420009085877109594140625 : Int) = (643540198875962745566494804163137044952249 : Int) * 392788469736137350420009085877109594140625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G028082P07LogArgument / pow2z (0 : Int)) = N3.frac (643540198875962745566494804163137044952249) (392788469736137350420009085877109594140625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (392788469736137350420009085877109594140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 392788469736137350420009085877109594140624 rfl
  have hInt41 : (4 : Int) * 392788469736137350420009085877109594140625 < (643540198875962745566494804163137044952249 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 359466717683338835019448068980972758294246 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G028082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G028082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G028082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 643540198875962745566494804163137044952249 : Int) - (Nat.log2 392788469736137350420009085877109594140625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G028082P07LogArgument (0) he hBridge42
theorem q11EdgeS001G028082P07LogDown_exact : rdn (q11EdgeS001G028082P07LogArgument / pow2z q11EdgeS001G028082P07LogK) = q11EdgeS001G028082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G028082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G028082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G028082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P07LogArgument = N3.frac (643540198875962745566494804163137044952249) (392788469736137350420009085877109594140625) := rfl
  have hInt10 : (392788469736137350420009085877109594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (785576939472274700840018171754219188281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (643540198875962745566494804163137044952249 : Int) * 1 * (785576939472274700840018171754219188281250 : Int) = (643540198875962745566494804163137044952249 : Int) * 392788469736137350420009085877109594140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P07LogArgument / pow2z q11EdgeS001G028082P07LogK) = N3.frac (643540198875962745566494804163137044952249) (785576939472274700840018171754219188281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (785576939472274700840018171754219188281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (900713725228 : Int) * 785576939472274700840018171754219188281250 ≤ (643540198875962745566494804163137044952249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 116941680398801032100461046770772097693224 rfl
  have hInt18 : (643540198875962745566494804163137044952249 : Int) * 1099511627776 < ((900713725228 : Int)+1) * 785576939472274700840018171754219188281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 668635259073473668739557124983447090588025 rfl
  have hBridge19 : (rdn (q11EdgeS001G028082P07LogArgument / pow2z q11EdgeS001G028082P07LogK)) = N3.frac (900713725228) 1099511627776 := root129_rdn_cert (900713725228 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G028082P07LogDown = N3.frac (225178431307) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (900713725228 : Int) * 274877906944 = (225178431307 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G028082P07LogArgument / pow2z q11EdgeS001G028082P07LogK)) = q11EdgeS001G028082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G028082P07LogUp_exact : rup (q11EdgeS001G028082P07LogArgument / pow2z q11EdgeS001G028082P07LogK) = q11EdgeS001G028082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G028082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G028082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G028082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P07LogArgument = N3.frac (643540198875962745566494804163137044952249) (392788469736137350420009085877109594140625) := rfl
  have hInt10 : (392788469736137350420009085877109594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (785576939472274700840018171754219188281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (643540198875962745566494804163137044952249 : Int) * 1 * (785576939472274700840018171754219188281250 : Int) = (643540198875962745566494804163137044952249 : Int) * 392788469736137350420009085877109594140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P07LogArgument / pow2z q11EdgeS001G028082P07LogK) = N3.frac (643540198875962745566494804163137044952249) (785576939472274700840018171754219188281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (785576939472274700840018171754219188281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((900713725229 : Int)-1) * 785576939472274700840018171754219188281250 < (643540198875962745566494804163137044952249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116941680398801032100461046770772097693223 rfl
  have hInt18 : (643540198875962745566494804163137044952249 : Int) * 1099511627776 ≤ (900713725229 : Int) * 785576939472274700840018171754219188281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 668635259073473668739557124983447090588026 rfl
  have hBridge19 : (rup (q11EdgeS001G028082P07LogArgument / pow2z q11EdgeS001G028082P07LogK)) = N3.frac (900713725229) 1099511627776 := root129_rup_cert (900713725229 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G028082P07LogUp = N3.frac (900713725229) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (900713725229 : Int) * 1099511627776 = (900713725229 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G028082P07LogArgument / pow2z q11EdgeS001G028082P07LogK)) = q11EdgeS001G028082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G028082P07LogY_exact : logCoordinate q11EdgeS001G028082P07LogDown = q11EdgeS001G028082P07LogY := by
  have hBridge1 : q11EdgeS001G028082P07LogDown = N3.frac (225178431307) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((225178431307 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-49699475637 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G028082P07LogDown - (1 : Rat)) = N3.frac (-49699475637) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((225178431307 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (500056338251 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G028082P07LogDown + (1 : Rat)) = N3.frac (500056338251) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (500056338251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (500056338251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-49699475637 : Int) * 274877906944 * (500056338251 : Int) = (-49699475637 : Int) * 274877906944 * (500056338251 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G028082P07LogDown - (1 : Rat)) / (q11EdgeS001G028082P07LogDown + (1 : Rat))) = N3.frac (-49699475637) (500056338251) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G028082P07LogDown = ((q11EdgeS001G028082P07LogDown - (1 : Rat)) / (q11EdgeS001G028082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G028082P07LogDown = N3.frac (-49699475637) (500056338251) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G028082P07LogY = N3.frac (-49699475637) (500056338251) := rfl
  have hInt23 : (500056338251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (500056338251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-49699475637 : Int) * 500056338251 = (-49699475637 : Int) * 500056338251 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G028082P07LogDown = q11EdgeS001G028082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G028082P07LogH0 : Rat := ((53949594843292809068543788922649935524410225386193845724848811210477909154719109296308878786938590292404577960066752116 : Rat) / 53771487800907062641502419839725709209903460085752039762362324582034891697856884673941162543002754776795302911128225055)
def q11EdgeS001G028082P07LogH1 : Rat := ((216321025595629985335643475070378228348059481788116105359576676613633444238749838453901904673207 : Rat) / 645112467388096910322768865768023378926995246548584871804945143130915975085355731861726777740165)
def q11EdgeS001G028082P07LogH2 : Rat := ((173214140747727042069117349479016847301409862980384890743694553199954336 : Rat) / 859956151897325971100682238724283174199149421688748164077344661711935055)
def q11EdgeS001G028082P07LogH3 : Rat := ((693136947576690368005549076967301090703814549895 : Rat) / 4814669389287868397518120812307484752974280806077)
def q11EdgeS001G028082P07LogH4 : Rat := ((2772850096582318592130932 : Rat) / 24755577801074854048161099)
def q11EdgeS001G028082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G028082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G028082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G028082P07LogP1 : Rat := ((2470037878592756555769 : Rat) / 250056341424998525739001)
def q11EdgeS001G028082P07LogP2 : Rat := ((6101087121683005174715859170771127607181361 : Rat) / 62528173886855433734001568991006295493172478001)
def q11EdgeS001G028082P07LogP3 : Rat := ((15069916291151477279113599985104332423797412481813171936493821609 : Rat) / 15635566398133199474557858885896057712711807667068148437769902940217001)
def q11EdgeS001G028082P07LogP4 : Rat := ((37223264066366216791537062511171573877140011220118706677000136036417991396899145812321 : Rat) / 3909772529624829759531932519806202296527243918476271950333000867460096818699125647646828956001)
def q11EdgeS001G028082P07LogP5 : Rat := ((91942872208785195097115394344217868675044858239470647763581427310290609997110609634728959833207515643829849 : Rat) / 977663414561946593481862178904103803816426547013673450224769537855179849051943357708021137145504632305369143838695001)
def q11EdgeS001G028082P07LogP6 : Rat := ((227102377022312696513483734276449932530417279456598440296843596571833375325213571985801599060372931273109315701902189829515348881 : Rat) / 244470936590431992861273970706306721883737323182685928307848904051166926393799287669036250943955630198078510244721070655309657015812969434001)
theorem q11EdgeS001G028082P07LogH6_exact : hsum (q11EdgeS001G028082P07LogY ^ 2) 6 0 = q11EdgeS001G028082P07LogH6 := by
  have hBridge1 : q11EdgeS001G028082P07LogY = N3.frac (-49699475637) (500056338251) := rfl
  have hInt2 : (500056338251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500056338251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250056341424998525739001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49699475637 : Int) * (-49699475637 : Int) * (250056341424998525739001 : Int) = (2470037878592756555769 : Int) * 500056338251 * 500056338251 := rfl
  have hBridge6 : (q11EdgeS001G028082P07LogY * q11EdgeS001G028082P07LogY) = N3.frac (2470037878592756555769) (250056341424998525739001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P07LogY ^ 2) = (q11EdgeS001G028082P07LogY * q11EdgeS001G028082P07LogY) := pow_two q11EdgeS001G028082P07LogY
  have hBridge8 : (q11EdgeS001G028082P07LogY ^ 2) = N3.frac (2470037878592756555769) (250056341424998525739001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G028082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G028082P07LogH5_exact : hsum (q11EdgeS001G028082P07LogY ^ 2) 5 1 = q11EdgeS001G028082P07LogH5 := by
  have hBridge1 : q11EdgeS001G028082P07LogY = N3.frac (-49699475637) (500056338251) := rfl
  have hInt2 : (500056338251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500056338251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250056341424998525739001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49699475637 : Int) * (-49699475637 : Int) * (250056341424998525739001 : Int) = (2470037878592756555769 : Int) * 500056338251 * 500056338251 := rfl
  have hBridge6 : (q11EdgeS001G028082P07LogY * q11EdgeS001G028082P07LogY) = N3.frac (2470037878592756555769) (250056341424998525739001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P07LogY ^ 2) = (q11EdgeS001G028082P07LogY * q11EdgeS001G028082P07LogY) := pow_two q11EdgeS001G028082P07LogY
  have hBridge8 : (q11EdgeS001G028082P07LogY ^ 2) = N3.frac (2470037878592756555769) (250056341424998525739001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (250056341424998525739001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2470037878592756555769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 250056341424998525739001 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G028082P07LogY ^ 2) * q11EdgeS001G028082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G028082P07LogY ^ 2) * q11EdgeS001G028082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G028082P07LogY ^ 2) * q11EdgeS001G028082P07LogH6)) = q11EdgeS001G028082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082P07LogY ^ 2) 5 0 q11EdgeS001G028082P07LogH6 q11EdgeS001G028082P07LogH5 q11EdgeS001G028082P07LogH6_exact hBridge32
theorem q11EdgeS001G028082P07LogH4_exact : hsum (q11EdgeS001G028082P07LogY ^ 2) 4 2 = q11EdgeS001G028082P07LogH4 := by
  have hBridge1 : q11EdgeS001G028082P07LogY = N3.frac (-49699475637) (500056338251) := rfl
  have hInt2 : (500056338251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500056338251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250056341424998525739001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49699475637 : Int) * (-49699475637 : Int) * (250056341424998525739001 : Int) = (2470037878592756555769 : Int) * 500056338251 * 500056338251 := rfl
  have hBridge6 : (q11EdgeS001G028082P07LogY * q11EdgeS001G028082P07LogY) = N3.frac (2470037878592756555769) (250056341424998525739001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P07LogY ^ 2) = (q11EdgeS001G028082P07LogY * q11EdgeS001G028082P07LogY) := pow_two q11EdgeS001G028082P07LogY
  have hBridge8 : (q11EdgeS001G028082P07LogY ^ 2) = N3.frac (2470037878592756555769) (250056341424998525739001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P07LogH4 = N3.frac (2772850096582318592130932) (24755577801074854048161099) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (250056341424998525739001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2750619755674983783129011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2470037878592756555769 : Int) * (1 : Int) * (2750619755674983783129011 : Int) = (2470037878592756555769 : Int) * 250056341424998525739001 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G028082P07LogY ^ 2) * q11EdgeS001G028082P07LogH5) = N3.frac (2470037878592756555769) (2750619755674983783129011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2750619755674983783129011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24755577801074854048161099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2750619755674983783129011 + (2470037878592756555769 : Int) * 9) * (24755577801074854048161099 : Int) = (2772850096582318592130932 : Int) * 9 * 2750619755674983783129011 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G028082P07LogY ^ 2) * q11EdgeS001G028082P07LogH5)) = N3.frac (2772850096582318592130932) (24755577801074854048161099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24755577801074854048161099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24755577801074854048161099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2772850096582318592130932 : Int) * 24755577801074854048161099 = (2772850096582318592130932 : Int) * 24755577801074854048161099 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G028082P07LogY ^ 2) * q11EdgeS001G028082P07LogH5)) = q11EdgeS001G028082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082P07LogY ^ 2) 4 1 q11EdgeS001G028082P07LogH5 q11EdgeS001G028082P07LogH4 q11EdgeS001G028082P07LogH5_exact hBridge32
theorem q11EdgeS001G028082P07LogH3_exact : hsum (q11EdgeS001G028082P07LogY ^ 2) 3 3 = q11EdgeS001G028082P07LogH3 := by
  have hBridge1 : q11EdgeS001G028082P07LogY = N3.frac (-49699475637) (500056338251) := rfl
  have hInt2 : (500056338251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500056338251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250056341424998525739001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49699475637 : Int) * (-49699475637 : Int) * (250056341424998525739001 : Int) = (2470037878592756555769 : Int) * 500056338251 * 500056338251 := rfl
  have hBridge6 : (q11EdgeS001G028082P07LogY * q11EdgeS001G028082P07LogY) = N3.frac (2470037878592756555769) (250056341424998525739001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P07LogY ^ 2) = (q11EdgeS001G028082P07LogY * q11EdgeS001G028082P07LogY) := pow_two q11EdgeS001G028082P07LogY
  have hBridge8 : (q11EdgeS001G028082P07LogY ^ 2) = N3.frac (2470037878592756555769) (250056341424998525739001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P07LogH3 = N3.frac (693136947576690368005549076967301090703814549895) (4814669389287868397518120812307484752974280806077) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082P07LogH4 = N3.frac (2772850096582318592130932) (24755577801074854048161099) := rfl
  have hInt19 : (250056341424998525739001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24755577801074854048161099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (687809912755409771074017258901069250424897258011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2470037878592756555769 : Int) * (2772850096582318592130932 : Int) * (687809912755409771074017258901069250424897258011 : Int) = (761004974468656704504545438033120039845327412 : Int) * 250056341424998525739001 * 24755577801074854048161099 := rfl
  have hBridge23 : ((q11EdgeS001G028082P07LogY ^ 2) * q11EdgeS001G028082P07LogH4) = N3.frac (761004974468656704504545438033120039845327412) (687809912755409771074017258901069250424897258011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (687809912755409771074017258901069250424897258011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4814669389287868397518120812307484752974280806077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 687809912755409771074017258901069250424897258011 + (761004974468656704504545438033120039845327412 : Int) * 7) * (4814669389287868397518120812307484752974280806077 : Int) = (693136947576690368005549076967301090703814549895 : Int) * 7 * 687809912755409771074017258901069250424897258011 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G028082P07LogY ^ 2) * q11EdgeS001G028082P07LogH4)) = N3.frac (693136947576690368005549076967301090703814549895) (4814669389287868397518120812307484752974280806077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4814669389287868397518120812307484752974280806077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4814669389287868397518120812307484752974280806077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (693136947576690368005549076967301090703814549895 : Int) * 4814669389287868397518120812307484752974280806077 = (693136947576690368005549076967301090703814549895 : Int) * 4814669389287868397518120812307484752974280806077 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G028082P07LogY ^ 2) * q11EdgeS001G028082P07LogH4)) = q11EdgeS001G028082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082P07LogY ^ 2) 3 2 q11EdgeS001G028082P07LogH4 q11EdgeS001G028082P07LogH3 q11EdgeS001G028082P07LogH4_exact hBridge32
theorem q11EdgeS001G028082P07LogH2_exact : hsum (q11EdgeS001G028082P07LogY ^ 2) 2 4 = q11EdgeS001G028082P07LogH2 := by
  have hBridge1 : q11EdgeS001G028082P07LogY = N3.frac (-49699475637) (500056338251) := rfl
  have hInt2 : (500056338251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500056338251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250056341424998525739001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49699475637 : Int) * (-49699475637 : Int) * (250056341424998525739001 : Int) = (2470037878592756555769 : Int) * 500056338251 * 500056338251 := rfl
  have hBridge6 : (q11EdgeS001G028082P07LogY * q11EdgeS001G028082P07LogY) = N3.frac (2470037878592756555769) (250056341424998525739001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P07LogY ^ 2) = (q11EdgeS001G028082P07LogY * q11EdgeS001G028082P07LogY) := pow_two q11EdgeS001G028082P07LogY
  have hBridge8 : (q11EdgeS001G028082P07LogY ^ 2) = N3.frac (2470037878592756555769) (250056341424998525739001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P07LogH2 = N3.frac (173214140747727042069117349479016847301409862980384890743694553199954336) (859956151897325971100682238724283174199149421688748164077344661711935055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082P07LogH3 = N3.frac (693136947576690368005549076967301090703814549895) (4814669389287868397518120812307484752974280806077) := rfl
  have hInt19 : (250056341424998525739001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4814669389287868397518120812307484752974280806077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (171991230379465194220136447744856634839829884337749632815468932342387011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2470037878592756555769 : Int) * (693136947576690368005549076967301090703814549895 : Int) * (171991230379465194220136447744856634839829884337749632815468932342387011 : Int) = (244582073652369569796180346832042492315995728527051585645124171513465 : Int) * 250056341424998525739001 * 4814669389287868397518120812307484752974280806077 := rfl
  have hBridge23 : ((q11EdgeS001G028082P07LogY ^ 2) * q11EdgeS001G028082P07LogH3) = N3.frac (244582073652369569796180346832042492315995728527051585645124171513465) (171991230379465194220136447744856634839829884337749632815468932342387011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (171991230379465194220136447744856634839829884337749632815468932342387011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (859956151897325971100682238724283174199149421688748164077344661711935055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 171991230379465194220136447744856634839829884337749632815468932342387011 + (244582073652369569796180346832042492315995728527051585645124171513465 : Int) * 5) * (859956151897325971100682238724283174199149421688748164077344661711935055 : Int) = (173214140747727042069117349479016847301409862980384890743694553199954336 : Int) * 5 * 171991230379465194220136447744856634839829884337749632815468932342387011 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G028082P07LogY ^ 2) * q11EdgeS001G028082P07LogH3)) = N3.frac (173214140747727042069117349479016847301409862980384890743694553199954336) (859956151897325971100682238724283174199149421688748164077344661711935055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (859956151897325971100682238724283174199149421688748164077344661711935055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (859956151897325971100682238724283174199149421688748164077344661711935055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (173214140747727042069117349479016847301409862980384890743694553199954336 : Int) * 859956151897325971100682238724283174199149421688748164077344661711935055 = (173214140747727042069117349479016847301409862980384890743694553199954336 : Int) * 859956151897325971100682238724283174199149421688748164077344661711935055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G028082P07LogY ^ 2) * q11EdgeS001G028082P07LogH3)) = q11EdgeS001G028082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082P07LogY ^ 2) 2 3 q11EdgeS001G028082P07LogH3 q11EdgeS001G028082P07LogH2 q11EdgeS001G028082P07LogH3_exact hBridge32
theorem q11EdgeS001G028082P07LogH1_exact : hsum (q11EdgeS001G028082P07LogY ^ 2) 1 5 = q11EdgeS001G028082P07LogH1 := by
  have hBridge1 : q11EdgeS001G028082P07LogY = N3.frac (-49699475637) (500056338251) := rfl
  have hInt2 : (500056338251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500056338251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250056341424998525739001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49699475637 : Int) * (-49699475637 : Int) * (250056341424998525739001 : Int) = (2470037878592756555769 : Int) * 500056338251 * 500056338251 := rfl
  have hBridge6 : (q11EdgeS001G028082P07LogY * q11EdgeS001G028082P07LogY) = N3.frac (2470037878592756555769) (250056341424998525739001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P07LogY ^ 2) = (q11EdgeS001G028082P07LogY * q11EdgeS001G028082P07LogY) := pow_two q11EdgeS001G028082P07LogY
  have hBridge8 : (q11EdgeS001G028082P07LogY ^ 2) = N3.frac (2470037878592756555769) (250056341424998525739001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P07LogH1 = N3.frac (216321025595629985335643475070378228348059481788116105359576676613633444238749838453901904673207) (645112467388096910322768865768023378926995246548584871804945143130915975085355731861726777740165) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082P07LogH2 = N3.frac (173214140747727042069117349479016847301409862980384890743694553199954336) (859956151897325971100682238724283174199149421688748164077344661711935055) := rfl
  have hInt19 : (250056341424998525739001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (859956151897325971100682238724283174199149421688748164077344661711935055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (215037489129365636774256288589341126308998415516194957268315047710305325028451910620575592580055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2470037878592756555769 : Int) * (173214140747727042069117349479016847301409862980384890743694553199954336 : Int) * (215037489129365636774256288589341126308998415516194957268315047710305325028451910620575592580055 : Int) = (427845488754782853795728827012367346353688757307049363753876301109373070099309277775437364384 : Int) * 250056341424998525739001 * 859956151897325971100682238724283174199149421688748164077344661711935055 := rfl
  have hBridge23 : ((q11EdgeS001G028082P07LogY ^ 2) * q11EdgeS001G028082P07LogH2) = N3.frac (427845488754782853795728827012367346353688757307049363753876301109373070099309277775437364384) (215037489129365636774256288589341126308998415516194957268315047710305325028451910620575592580055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (215037489129365636774256288589341126308998415516194957268315047710305325028451910620575592580055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (645112467388096910322768865768023378926995246548584871804945143130915975085355731861726777740165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 215037489129365636774256288589341126308998415516194957268315047710305325028451910620575592580055 + (427845488754782853795728827012367346353688757307049363753876301109373070099309277775437364384 : Int) * 3) * (645112467388096910322768865768023378926995246548584871804945143130915975085355731861726777740165 : Int) = (216321025595629985335643475070378228348059481788116105359576676613633444238749838453901904673207 : Int) * 3 * 215037489129365636774256288589341126308998415516194957268315047710305325028451910620575592580055 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G028082P07LogY ^ 2) * q11EdgeS001G028082P07LogH2)) = N3.frac (216321025595629985335643475070378228348059481788116105359576676613633444238749838453901904673207) (645112467388096910322768865768023378926995246548584871804945143130915975085355731861726777740165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (645112467388096910322768865768023378926995246548584871804945143130915975085355731861726777740165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (645112467388096910322768865768023378926995246548584871804945143130915975085355731861726777740165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (216321025595629985335643475070378228348059481788116105359576676613633444238749838453901904673207 : Int) * 645112467388096910322768865768023378926995246548584871804945143130915975085355731861726777740165 = (216321025595629985335643475070378228348059481788116105359576676613633444238749838453901904673207 : Int) * 645112467388096910322768865768023378926995246548584871804945143130915975085355731861726777740165 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G028082P07LogY ^ 2) * q11EdgeS001G028082P07LogH2)) = q11EdgeS001G028082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082P07LogY ^ 2) 1 4 q11EdgeS001G028082P07LogH2 q11EdgeS001G028082P07LogH1 q11EdgeS001G028082P07LogH2_exact hBridge32
theorem q11EdgeS001G028082P07LogH0_exact : hsum (q11EdgeS001G028082P07LogY ^ 2) 0 6 = q11EdgeS001G028082P07LogH0 := by
  have hBridge1 : q11EdgeS001G028082P07LogY = N3.frac (-49699475637) (500056338251) := rfl
  have hInt2 : (500056338251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500056338251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250056341424998525739001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49699475637 : Int) * (-49699475637 : Int) * (250056341424998525739001 : Int) = (2470037878592756555769 : Int) * 500056338251 * 500056338251 := rfl
  have hBridge6 : (q11EdgeS001G028082P07LogY * q11EdgeS001G028082P07LogY) = N3.frac (2470037878592756555769) (250056341424998525739001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P07LogY ^ 2) = (q11EdgeS001G028082P07LogY * q11EdgeS001G028082P07LogY) := pow_two q11EdgeS001G028082P07LogY
  have hBridge8 : (q11EdgeS001G028082P07LogY ^ 2) = N3.frac (2470037878592756555769) (250056341424998525739001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P07LogH0 = N3.frac (53949594843292809068543788922649935524410225386193845724848811210477909154719109296308878786938590292404577960066752116) (53771487800907062641502419839725709209903460085752039762362324582034891697856884673941162543002754776795302911128225055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082P07LogH1 = N3.frac (216321025595629985335643475070378228348059481788116105359576676613633444238749838453901904673207) (645112467388096910322768865768023378926995246548584871804945143130915975085355731861726777740165) := rfl
  have hInt19 : (250056341424998525739001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (645112467388096910322768865768023378926995246548584871804945143130915975085355731861726777740165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53771487800907062641502419839725709209903460085752039762362324582034891697856884673941162543002754776795302911128225055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2470037878592756555769 : Int) * (216321025595629985335643475070378228348059481788116105359576676613633444238749838453901904673207 : Int) * (53771487800907062641502419839725709209903460085752039762362324582034891697856884673941162543002754776795302911128225055 : Int) = (178107042385746427041369082924226314506765300441805962486486628443017456862224622367716243935835515609275048938527061 : Int) * 250056341424998525739001 * 645112467388096910322768865768023378926995246548584871804945143130915975085355731861726777740165 := rfl
  have hBridge23 : ((q11EdgeS001G028082P07LogY ^ 2) * q11EdgeS001G028082P07LogH1) = N3.frac (178107042385746427041369082924226314506765300441805962486486628443017456862224622367716243935835515609275048938527061) (53771487800907062641502419839725709209903460085752039762362324582034891697856884673941162543002754776795302911128225055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53771487800907062641502419839725709209903460085752039762362324582034891697856884673941162543002754776795302911128225055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (53771487800907062641502419839725709209903460085752039762362324582034891697856884673941162543002754776795302911128225055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 53771487800907062641502419839725709209903460085752039762362324582034891697856884673941162543002754776795302911128225055 + (178107042385746427041369082924226314506765300441805962486486628443017456862224622367716243935835515609275048938527061 : Int) * 1) * (53771487800907062641502419839725709209903460085752039762362324582034891697856884673941162543002754776795302911128225055 : Int) = (53949594843292809068543788922649935524410225386193845724848811210477909154719109296308878786938590292404577960066752116 : Int) * 1 * 53771487800907062641502419839725709209903460085752039762362324582034891697856884673941162543002754776795302911128225055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G028082P07LogY ^ 2) * q11EdgeS001G028082P07LogH1)) = N3.frac (53949594843292809068543788922649935524410225386193845724848811210477909154719109296308878786938590292404577960066752116) (53771487800907062641502419839725709209903460085752039762362324582034891697856884673941162543002754776795302911128225055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (53771487800907062641502419839725709209903460085752039762362324582034891697856884673941162543002754776795302911128225055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (53771487800907062641502419839725709209903460085752039762362324582034891697856884673941162543002754776795302911128225055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53949594843292809068543788922649935524410225386193845724848811210477909154719109296308878786938590292404577960066752116 : Int) * 53771487800907062641502419839725709209903460085752039762362324582034891697856884673941162543002754776795302911128225055 = (53949594843292809068543788922649935524410225386193845724848811210477909154719109296308878786938590292404577960066752116 : Int) * 53771487800907062641502419839725709209903460085752039762362324582034891697856884673941162543002754776795302911128225055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G028082P07LogY ^ 2) * q11EdgeS001G028082P07LogH1)) = q11EdgeS001G028082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082P07LogY ^ 2) 0 5 q11EdgeS001G028082P07LogH1 q11EdgeS001G028082P07LogH0 q11EdgeS001G028082P07LogH1_exact hBridge32
theorem q11EdgeS001G028082P07LogP0_exact : (q11EdgeS001G028082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G028082P07LogP0 := by
  have hBridge1 : q11EdgeS001G028082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G028082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G028082P07LogP1_exact : (q11EdgeS001G028082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G028082P07LogP1 := by
  have hBridge1 : q11EdgeS001G028082P07LogP1 = N3.frac (2470037878592756555769) (250056341424998525739001) := rfl
  have hBridge2 : q11EdgeS001G028082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G028082P07LogY = N3.frac (-49699475637) (500056338251) := rfl
  have hInt4 : (500056338251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500056338251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250056341424998525739001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49699475637 : Int) * (-49699475637 : Int) * (250056341424998525739001 : Int) = (2470037878592756555769 : Int) * 500056338251 * 500056338251 := rfl
  have hBridge8 : (q11EdgeS001G028082P07LogY * q11EdgeS001G028082P07LogY) = N3.frac (2470037878592756555769) (250056341424998525739001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P07LogY ^ 2) = (q11EdgeS001G028082P07LogY * q11EdgeS001G028082P07LogY) := pow_two q11EdgeS001G028082P07LogY
  have hBridge10 : (q11EdgeS001G028082P07LogY ^ 2) = N3.frac (2470037878592756555769) (250056341424998525739001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250056341424998525739001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (250056341424998525739001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2470037878592756555769 : Int) * (250056341424998525739001 : Int) = (2470037878592756555769 : Int) * 1 * 250056341424998525739001 := rfl
  have hBridge15 : (q11EdgeS001G028082P07LogP0 * (q11EdgeS001G028082P07LogY ^ 2)) = N3.frac (2470037878592756555769) (250056341424998525739001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (250056341424998525739001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (250056341424998525739001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2470037878592756555769 : Int) * 250056341424998525739001 = (2470037878592756555769 : Int) * 250056341424998525739001 := rfl
  have hBridge19 : (q11EdgeS001G028082P07LogP0 * (q11EdgeS001G028082P07LogY ^ 2)) = q11EdgeS001G028082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P07LogY ^ 2) 0 q11EdgeS001G028082P07LogP0 q11EdgeS001G028082P07LogP1 q11EdgeS001G028082P07LogP0_exact hBridge19
theorem q11EdgeS001G028082P07LogP2_exact : (q11EdgeS001G028082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G028082P07LogP2 := by
  have hBridge1 : q11EdgeS001G028082P07LogP2 = N3.frac (6101087121683005174715859170771127607181361) (62528173886855433734001568991006295493172478001) := rfl
  have hBridge2 : q11EdgeS001G028082P07LogP1 = N3.frac (2470037878592756555769) (250056341424998525739001) := rfl
  have hBridge3 : q11EdgeS001G028082P07LogY = N3.frac (-49699475637) (500056338251) := rfl
  have hInt4 : (500056338251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500056338251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250056341424998525739001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49699475637 : Int) * (-49699475637 : Int) * (250056341424998525739001 : Int) = (2470037878592756555769 : Int) * 500056338251 * 500056338251 := rfl
  have hBridge8 : (q11EdgeS001G028082P07LogY * q11EdgeS001G028082P07LogY) = N3.frac (2470037878592756555769) (250056341424998525739001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P07LogY ^ 2) = (q11EdgeS001G028082P07LogY * q11EdgeS001G028082P07LogY) := pow_two q11EdgeS001G028082P07LogY
  have hBridge10 : (q11EdgeS001G028082P07LogY ^ 2) = N3.frac (2470037878592756555769) (250056341424998525739001) := hBridge9.trans hBridge8
  have hInt11 : (250056341424998525739001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250056341424998525739001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (62528173886855433734001568991006295493172478001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2470037878592756555769 : Int) * (2470037878592756555769 : Int) * (62528173886855433734001568991006295493172478001 : Int) = (6101087121683005174715859170771127607181361 : Int) * 250056341424998525739001 * 250056341424998525739001 := rfl
  have hBridge15 : (q11EdgeS001G028082P07LogP1 * (q11EdgeS001G028082P07LogY ^ 2)) = N3.frac (6101087121683005174715859170771127607181361) (62528173886855433734001568991006295493172478001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (62528173886855433734001568991006295493172478001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (62528173886855433734001568991006295493172478001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6101087121683005174715859170771127607181361 : Int) * 62528173886855433734001568991006295493172478001 = (6101087121683005174715859170771127607181361 : Int) * 62528173886855433734001568991006295493172478001 := rfl
  have hBridge19 : (q11EdgeS001G028082P07LogP1 * (q11EdgeS001G028082P07LogY ^ 2)) = q11EdgeS001G028082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P07LogY ^ 2) 1 q11EdgeS001G028082P07LogP1 q11EdgeS001G028082P07LogP2 q11EdgeS001G028082P07LogP1_exact hBridge19
theorem q11EdgeS001G028082P07LogP3_exact : (q11EdgeS001G028082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G028082P07LogP3 := by
  have hBridge1 : q11EdgeS001G028082P07LogP3 = N3.frac (15069916291151477279113599985104332423797412481813171936493821609) (15635566398133199474557858885896057712711807667068148437769902940217001) := rfl
  have hBridge2 : q11EdgeS001G028082P07LogP2 = N3.frac (6101087121683005174715859170771127607181361) (62528173886855433734001568991006295493172478001) := rfl
  have hBridge3 : q11EdgeS001G028082P07LogY = N3.frac (-49699475637) (500056338251) := rfl
  have hInt4 : (500056338251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500056338251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250056341424998525739001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49699475637 : Int) * (-49699475637 : Int) * (250056341424998525739001 : Int) = (2470037878592756555769 : Int) * 500056338251 * 500056338251 := rfl
  have hBridge8 : (q11EdgeS001G028082P07LogY * q11EdgeS001G028082P07LogY) = N3.frac (2470037878592756555769) (250056341424998525739001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P07LogY ^ 2) = (q11EdgeS001G028082P07LogY * q11EdgeS001G028082P07LogY) := pow_two q11EdgeS001G028082P07LogY
  have hBridge10 : (q11EdgeS001G028082P07LogY ^ 2) = N3.frac (2470037878592756555769) (250056341424998525739001) := hBridge9.trans hBridge8
  have hInt11 : (62528173886855433734001568991006295493172478001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250056341424998525739001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15635566398133199474557858885896057712711807667068148437769902940217001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6101087121683005174715859170771127607181361 : Int) * (2470037878592756555769 : Int) * (15635566398133199474557858885896057712711807667068148437769902940217001 : Int) = (15069916291151477279113599985104332423797412481813171936493821609 : Int) * 62528173886855433734001568991006295493172478001 * 250056341424998525739001 := rfl
  have hBridge15 : (q11EdgeS001G028082P07LogP2 * (q11EdgeS001G028082P07LogY ^ 2)) = N3.frac (15069916291151477279113599985104332423797412481813171936493821609) (15635566398133199474557858885896057712711807667068148437769902940217001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15635566398133199474557858885896057712711807667068148437769902940217001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15635566398133199474557858885896057712711807667068148437769902940217001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15069916291151477279113599985104332423797412481813171936493821609 : Int) * 15635566398133199474557858885896057712711807667068148437769902940217001 = (15069916291151477279113599985104332423797412481813171936493821609 : Int) * 15635566398133199474557858885896057712711807667068148437769902940217001 := rfl
  have hBridge19 : (q11EdgeS001G028082P07LogP2 * (q11EdgeS001G028082P07LogY ^ 2)) = q11EdgeS001G028082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P07LogY ^ 2) 2 q11EdgeS001G028082P07LogP2 q11EdgeS001G028082P07LogP3 q11EdgeS001G028082P07LogP2_exact hBridge19
theorem q11EdgeS001G028082P07LogP4_exact : (q11EdgeS001G028082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G028082P07LogP4 := by
  have hBridge1 : q11EdgeS001G028082P07LogP4 = N3.frac (37223264066366216791537062511171573877140011220118706677000136036417991396899145812321) (3909772529624829759531932519806202296527243918476271950333000867460096818699125647646828956001) := rfl
  have hBridge2 : q11EdgeS001G028082P07LogP3 = N3.frac (15069916291151477279113599985104332423797412481813171936493821609) (15635566398133199474557858885896057712711807667068148437769902940217001) := rfl
  have hBridge3 : q11EdgeS001G028082P07LogY = N3.frac (-49699475637) (500056338251) := rfl
  have hInt4 : (500056338251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500056338251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250056341424998525739001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49699475637 : Int) * (-49699475637 : Int) * (250056341424998525739001 : Int) = (2470037878592756555769 : Int) * 500056338251 * 500056338251 := rfl
  have hBridge8 : (q11EdgeS001G028082P07LogY * q11EdgeS001G028082P07LogY) = N3.frac (2470037878592756555769) (250056341424998525739001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P07LogY ^ 2) = (q11EdgeS001G028082P07LogY * q11EdgeS001G028082P07LogY) := pow_two q11EdgeS001G028082P07LogY
  have hBridge10 : (q11EdgeS001G028082P07LogY ^ 2) = N3.frac (2470037878592756555769) (250056341424998525739001) := hBridge9.trans hBridge8
  have hInt11 : (15635566398133199474557858885896057712711807667068148437769902940217001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250056341424998525739001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3909772529624829759531932519806202296527243918476271950333000867460096818699125647646828956001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15069916291151477279113599985104332423797412481813171936493821609 : Int) * (2470037878592756555769 : Int) * (3909772529624829759531932519806202296527243918476271950333000867460096818699125647646828956001 : Int) = (37223264066366216791537062511171573877140011220118706677000136036417991396899145812321 : Int) * 15635566398133199474557858885896057712711807667068148437769902940217001 * 250056341424998525739001 := rfl
  have hBridge15 : (q11EdgeS001G028082P07LogP3 * (q11EdgeS001G028082P07LogY ^ 2)) = N3.frac (37223264066366216791537062511171573877140011220118706677000136036417991396899145812321) (3909772529624829759531932519806202296527243918476271950333000867460096818699125647646828956001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3909772529624829759531932519806202296527243918476271950333000867460096818699125647646828956001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3909772529624829759531932519806202296527243918476271950333000867460096818699125647646828956001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37223264066366216791537062511171573877140011220118706677000136036417991396899145812321 : Int) * 3909772529624829759531932519806202296527243918476271950333000867460096818699125647646828956001 = (37223264066366216791537062511171573877140011220118706677000136036417991396899145812321 : Int) * 3909772529624829759531932519806202296527243918476271950333000867460096818699125647646828956001 := rfl
  have hBridge19 : (q11EdgeS001G028082P07LogP3 * (q11EdgeS001G028082P07LogY ^ 2)) = q11EdgeS001G028082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P07LogY ^ 2) 3 q11EdgeS001G028082P07LogP3 q11EdgeS001G028082P07LogP4 q11EdgeS001G028082P07LogP3_exact hBridge19
theorem q11EdgeS001G028082P07LogP5_exact : (q11EdgeS001G028082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G028082P07LogP5 := by
  have hBridge1 : q11EdgeS001G028082P07LogP5 = N3.frac (91942872208785195097115394344217868675044858239470647763581427310290609997110609634728959833207515643829849) (977663414561946593481862178904103803816426547013673450224769537855179849051943357708021137145504632305369143838695001) := rfl
  have hBridge2 : q11EdgeS001G028082P07LogP4 = N3.frac (37223264066366216791537062511171573877140011220118706677000136036417991396899145812321) (3909772529624829759531932519806202296527243918476271950333000867460096818699125647646828956001) := rfl
  have hBridge3 : q11EdgeS001G028082P07LogY = N3.frac (-49699475637) (500056338251) := rfl
  have hInt4 : (500056338251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500056338251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250056341424998525739001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49699475637 : Int) * (-49699475637 : Int) * (250056341424998525739001 : Int) = (2470037878592756555769 : Int) * 500056338251 * 500056338251 := rfl
  have hBridge8 : (q11EdgeS001G028082P07LogY * q11EdgeS001G028082P07LogY) = N3.frac (2470037878592756555769) (250056341424998525739001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P07LogY ^ 2) = (q11EdgeS001G028082P07LogY * q11EdgeS001G028082P07LogY) := pow_two q11EdgeS001G028082P07LogY
  have hBridge10 : (q11EdgeS001G028082P07LogY ^ 2) = N3.frac (2470037878592756555769) (250056341424998525739001) := hBridge9.trans hBridge8
  have hInt11 : (3909772529624829759531932519806202296527243918476271950333000867460096818699125647646828956001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250056341424998525739001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (977663414561946593481862178904103803816426547013673450224769537855179849051943357708021137145504632305369143838695001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37223264066366216791537062511171573877140011220118706677000136036417991396899145812321 : Int) * (2470037878592756555769 : Int) * (977663414561946593481862178904103803816426547013673450224769537855179849051943357708021137145504632305369143838695001 : Int) = (91942872208785195097115394344217868675044858239470647763581427310290609997110609634728959833207515643829849 : Int) * 3909772529624829759531932519806202296527243918476271950333000867460096818699125647646828956001 * 250056341424998525739001 := rfl
  have hBridge15 : (q11EdgeS001G028082P07LogP4 * (q11EdgeS001G028082P07LogY ^ 2)) = N3.frac (91942872208785195097115394344217868675044858239470647763581427310290609997110609634728959833207515643829849) (977663414561946593481862178904103803816426547013673450224769537855179849051943357708021137145504632305369143838695001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (977663414561946593481862178904103803816426547013673450224769537855179849051943357708021137145504632305369143838695001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (977663414561946593481862178904103803816426547013673450224769537855179849051943357708021137145504632305369143838695001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (91942872208785195097115394344217868675044858239470647763581427310290609997110609634728959833207515643829849 : Int) * 977663414561946593481862178904103803816426547013673450224769537855179849051943357708021137145504632305369143838695001 = (91942872208785195097115394344217868675044858239470647763581427310290609997110609634728959833207515643829849 : Int) * 977663414561946593481862178904103803816426547013673450224769537855179849051943357708021137145504632305369143838695001 := rfl
  have hBridge19 : (q11EdgeS001G028082P07LogP4 * (q11EdgeS001G028082P07LogY ^ 2)) = q11EdgeS001G028082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P07LogY ^ 2) 4 q11EdgeS001G028082P07LogP4 q11EdgeS001G028082P07LogP5 q11EdgeS001G028082P07LogP4_exact hBridge19
theorem q11EdgeS001G028082P07LogP6_exact : (q11EdgeS001G028082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G028082P07LogP6 := by
  have hBridge1 : q11EdgeS001G028082P07LogP6 = N3.frac (227102377022312696513483734276449932530417279456598440296843596571833375325213571985801599060372931273109315701902189829515348881) (244470936590431992861273970706306721883737323182685928307848904051166926393799287669036250943955630198078510244721070655309657015812969434001) := rfl
  have hBridge2 : q11EdgeS001G028082P07LogP5 = N3.frac (91942872208785195097115394344217868675044858239470647763581427310290609997110609634728959833207515643829849) (977663414561946593481862178904103803816426547013673450224769537855179849051943357708021137145504632305369143838695001) := rfl
  have hBridge3 : q11EdgeS001G028082P07LogY = N3.frac (-49699475637) (500056338251) := rfl
  have hInt4 : (500056338251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500056338251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250056341424998525739001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49699475637 : Int) * (-49699475637 : Int) * (250056341424998525739001 : Int) = (2470037878592756555769 : Int) * 500056338251 * 500056338251 := rfl
  have hBridge8 : (q11EdgeS001G028082P07LogY * q11EdgeS001G028082P07LogY) = N3.frac (2470037878592756555769) (250056341424998525739001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P07LogY ^ 2) = (q11EdgeS001G028082P07LogY * q11EdgeS001G028082P07LogY) := pow_two q11EdgeS001G028082P07LogY
  have hBridge10 : (q11EdgeS001G028082P07LogY ^ 2) = N3.frac (2470037878592756555769) (250056341424998525739001) := hBridge9.trans hBridge8
  have hInt11 : (977663414561946593481862178904103803816426547013673450224769537855179849051943357708021137145504632305369143838695001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250056341424998525739001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (244470936590431992861273970706306721883737323182685928307848904051166926393799287669036250943955630198078510244721070655309657015812969434001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91942872208785195097115394344217868675044858239470647763581427310290609997110609634728959833207515643829849 : Int) * (2470037878592756555769 : Int) * (244470936590431992861273970706306721883737323182685928307848904051166926393799287669036250943955630198078510244721070655309657015812969434001 : Int) = (227102377022312696513483734276449932530417279456598440296843596571833375325213571985801599060372931273109315701902189829515348881 : Int) * 977663414561946593481862178904103803816426547013673450224769537855179849051943357708021137145504632305369143838695001 * 250056341424998525739001 := rfl
  have hBridge15 : (q11EdgeS001G028082P07LogP5 * (q11EdgeS001G028082P07LogY ^ 2)) = N3.frac (227102377022312696513483734276449932530417279456598440296843596571833375325213571985801599060372931273109315701902189829515348881) (244470936590431992861273970706306721883737323182685928307848904051166926393799287669036250943955630198078510244721070655309657015812969434001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (244470936590431992861273970706306721883737323182685928307848904051166926393799287669036250943955630198078510244721070655309657015812969434001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (244470936590431992861273970706306721883737323182685928307848904051166926393799287669036250943955630198078510244721070655309657015812969434001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (227102377022312696513483734276449932530417279456598440296843596571833375325213571985801599060372931273109315701902189829515348881 : Int) * 244470936590431992861273970706306721883737323182685928307848904051166926393799287669036250943955630198078510244721070655309657015812969434001 = (227102377022312696513483734276449932530417279456598440296843596571833375325213571985801599060372931273109315701902189829515348881 : Int) * 244470936590431992861273970706306721883737323182685928307848904051166926393799287669036250943955630198078510244721070655309657015812969434001 := rfl
  have hBridge19 : (q11EdgeS001G028082P07LogP5 * (q11EdgeS001G028082P07LogY ^ 2)) = q11EdgeS001G028082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P07LogY ^ 2) 5 q11EdgeS001G028082P07LogP5 q11EdgeS001G028082P07LogP6 q11EdgeS001G028082P07LogP5_exact hBridge19
def q11EdgeS001G028082P07LogPositive : QI := ⟨((16963858861 : Rat) / 34359738368), ((542843483555 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G028082P07LogPositive_exact : logPos q11EdgeS001G028082P07LogArgument q11EdgeS001G028082P07LogK = q11EdgeS001G028082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G028082P07LogArgument q11EdgeS001G028082P07LogK q11EdgeS001G028082P07LogDown q11EdgeS001G028082P07LogUp q11EdgeS001G028082P07LogY q11EdgeS001G028082P07LogH0 q11EdgeS001G028082P07LogP6 q11EdgeS001G028082P07LogPositive
    q11EdgeS001G028082P07LogDown_exact q11EdgeS001G028082P07LogUp_exact q11EdgeS001G028082P07LogY_exact q11EdgeS001G028082P07LogH0_exact q11EdgeS001G028082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P07LogDown = N3.frac (225178431307) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G028082P07LogUp = N3.frac (900713725229) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G028082P07LogY = N3.frac (-49699475637) (500056338251) := rfl
  have hBridge7 : q11EdgeS001G028082P07LogH0 = N3.frac (53949594843292809068543788922649935524410225386193845724848811210477909154719109296308878786938590292404577960066752116) (53771487800907062641502419839725709209903460085752039762362324582034891697856884673941162543002754776795302911128225055) := rfl
  have hBridge8 : q11EdgeS001G028082P07LogP6 = N3.frac (227102377022312696513483734276449932530417279456598440296843596571833375325213571985801599060372931273109315701902189829515348881) (244470936590431992861273970706306721883737323182685928307848904051166926393799287669036250943955630198078510244721070655309657015812969434001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (225178431307 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 225178431306 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G028082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (500056338251 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 500056338250 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-49699475637 : Int) * 1 < (0 : Int) * 500056338251 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49699475636 rfl
  have hBridge16 : q11EdgeS001G028082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G028082P07LogY) = N3.frac (49699475637) (500056338251) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-49699475637) (500056338251))
  have hInt18 : (500056338251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (53771487800907062641502419839725709209903460085752039762362324582034891697856884673941162543002754776795302911128225055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26888773292029902260873979606208892451728350595696099461121056240012692000747674014301419821875956875889957998315140700136333078805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-49699475637 : Int) * (53949594843292809068543788922649935524410225386193845724848811210477909154719109296308878786938590292404577960066752116 : Int) * (26888773292029902260873979606208892451728350595696099461121056240012692000747674014301419821875956875889957998315140700136333078805 : Int) = (-2681266574540251797159384700628910948075046815374819951761460098263559325161661636050243335298240582052486028473604705682860197892 : Int) * 500056338251 * 53771487800907062641502419839725709209903460085752039762362324582034891697856884673941162543002754776795302911128225055 := rfl
  have hBridge22 : (q11EdgeS001G028082P07LogY * q11EdgeS001G028082P07LogH0) = N3.frac (-2681266574540251797159384700628910948075046815374819951761460098263559325161661636050243335298240582052486028473604705682860197892) (26888773292029902260873979606208892451728350595696099461121056240012692000747674014301419821875956875889957998315140700136333078805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26888773292029902260873979606208892451728350595696099461121056240012692000747674014301419821875956875889957998315140700136333078805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26888773292029902260873979606208892451728350595696099461121056240012692000747674014301419821875956875889957998315140700136333078805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2681266574540251797159384700628910948075046815374819951761460098263559325161661636050243335298240582052486028473604705682860197892 : Int) * (26888773292029902260873979606208892451728350595696099461121056240012692000747674014301419821875956875889957998315140700136333078805 : Int) = (-5362533149080503594318769401257821896150093630749639903522920196527118650323323272100486670596481164104972056947209411365720395784 : Int) * 1 * 26888773292029902260873979606208892451728350595696099461121056240012692000747674014301419821875956875889957998315140700136333078805 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G028082P07LogY * q11EdgeS001G028082P07LogH0)) = N3.frac (-5362533149080503594318769401257821896150093630749639903522920196527118650323323272100486670596481164104972056947209411365720395784) (26888773292029902260873979606208892451728350595696099461121056240012692000747674014301419821875956875889957998315140700136333078805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (500056338251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (244470936590431992861273970706306721883737323182685928307848904051166926393799287669036250943955630198078510244721070655309657015812969434001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (122249241360203833272449234014294779497249134777474498432607627622409972756041716223630444841211594658266217649188408494758396077846165499041528076272251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49699475637 : Int) * (227102377022312696513483734276449932530417279456598440296843596571833375325213571985801599060372931273109315701902189829515348881 : Int) * (122249241360203833272449234014294779497249134777474498432607627622409972756041716223630444841211594658266217649188408494758396077846165499041528076272251 : Int) = (11286869053925218465767659693668205244645767341797034782425177375821289557398928872730092282416646589942171828964429437988947265228814712197 : Int) * 500056338251 * 244470936590431992861273970706306721883737323182685928307848904051166926393799287669036250943955630198078510244721070655309657015812969434001 := rfl
  have hBridge32 : ((-q11EdgeS001G028082P07LogY) * q11EdgeS001G028082P07LogP6) = N3.frac (11286869053925218465767659693668205244645767341797034782425177375821289557398928872730092282416646589942171828964429437988947265228814712197) (122249241360203833272449234014294779497249134777474498432607627622409972756041716223630444841211594658266217649188408494758396077846165499041528076272251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (500056338251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (500056338251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (250056341424998525739001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-49699475637 : Int) * (-49699475637 : Int) * (250056341424998525739001 : Int) = (2470037878592756555769 : Int) * 500056338251 * 500056338251 := rfl
  have hBridge37 : (q11EdgeS001G028082P07LogY * q11EdgeS001G028082P07LogY) = N3.frac (2470037878592756555769) (250056341424998525739001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G028082P07LogY ^ 2) = (q11EdgeS001G028082P07LogY * q11EdgeS001G028082P07LogY) := pow_two q11EdgeS001G028082P07LogY
  have hBridge39 : (q11EdgeS001G028082P07LogY ^ 2) = N3.frac (2470037878592756555769) (250056341424998525739001) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (250056341424998525739001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (250056341424998525739001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 250056341424998525739001 - (2470037878592756555769 : Int) * 1) * (250056341424998525739001 : Int) = (247586303546405769183232 : Int) * 1 * 250056341424998525739001 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G028082P07LogY ^ 2)) = N3.frac (247586303546405769183232) (250056341424998525739001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (122249241360203833272449234014294779497249134777474498432607627622409972756041716223630444841211594658266217649188408494758396077846165499041528076272251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (250056341424998525739001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (121041672477654613077204985150755709413334115821927955366495981865904493071260122989977175214106705237117773305665296447304368100116526353581167431647232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (247586303546405769183232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (11286869053925218465767659693668205244645767341797034782425177375821289557398928872730092282416646589942171828964429437988947265228814712197 : Int) * 250056341424998525739001 * (121041672477654613077204985150755709413334115821927955366495981865904493071260122989977175214106705237117773305665296447304368100116526353581167431647232 : Int) = (11286869053925218465767659693668205244645767341797034782425177375821289557398928872730092282416646589942171828964429437988947265228814712197 : Int) * 122249241360203833272449234014294779497249134777474498432607627622409972756041716223630444841211594658266217649188408494758396077846165499041528076272251 * (247586303546405769183232 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G028082P07LogY) * q11EdgeS001G028082P07LogP6) / ((1 : Rat) - (q11EdgeS001G028082P07LogY ^ 2))) = N3.frac (11286869053925218465767659693668205244645767341797034782425177375821289557398928872730092282416646589942171828964429437988947265228814712197) (121041672477654613077204985150755709413334115821927955366495981865904493071260122989977175214106705237117773305665296447304368100116526353581167431647232) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (121041672477654613077204985150755709413334115821927955366495981865904493071260122989977175214106705237117773305665296447304368100116526353581167431647232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (60520836238827306538602492575377854706667057910963977683247990932952246535630061494988587607053352618558886652832648223652184050058263176790583715823616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (11286869053925218465767659693668205244645767341797034782425177375821289557398928872730092282416646589942171828964429437988947265228814712197 : Int) * (60520836238827306538602492575377854706667057910963977683247990932952246535630061494988587607053352618558886652832648223652184050058263176790583715823616 : Int) = (11286869053925218465767659693668205244645767341797034782425177375821289557398928872730092282416646589942171828964429437988947265228814712197 : Int) * 1 * 121041672477654613077204985150755709413334115821927955366495981865904493071260122989977175214106705237117773305665296447304368100116526353581167431647232 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G028082P07LogY) * q11EdgeS001G028082P07LogP6) / ((1 : Rat) - (q11EdgeS001G028082P07LogY ^ 2)))) = N3.frac (11286869053925218465767659693668205244645767341797034782425177375821289557398928872730092282416646589942171828964429437988947265228814712197) (60520836238827306538602492575377854706667057910963977683247990932952246535630061494988587607053352618558886652832648223652184050058263176790583715823616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G028082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G028082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G028082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G028082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((900713725229 : Int) * 274877906944 - (225178431307 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS001G028082P07LogUp - q11EdgeS001G028082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (900713725228 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (225178431307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (900713725228 : Int) = (1 : Int) * 1099511627776 * (225178431307 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G028082P07LogUp - q11EdgeS001G028082P07LogDown) / q11EdgeS001G028082P07LogDown) = N3.frac (1) (900713725228) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (26888773292029902260873979606208892451728350595696099461121056240012692000747674014301419821875956875889957998315140700136333078805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (60520836238827306538602492575377854706667057910963977683247990932952246535630061494988587607053352618558886652832648223652184050058263176790583715823616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3328645993135501859623137091645782008866688185103018772578639501312373559459653382224372318387934394020738765905795652300870122753204474723482104370298880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-5362533149080503594318769401257821896150093630749639903522920196527118650323323272100486670596481164104972056947209411365720395784 : Int) * 60520836238827306538602492575377854706667057910963977683247990932952246535630061494988587607053352618558886652832648223652184050058263176790583715823616 - (11286869053925218465767659693668205244645767341797034782425177375821289557398928872730092282416646589942171828964429437988947265228814712197 : Int) * 26888773292029902260873979606208892451728350595696099461121056240012692000747674014301419821875956875889957998315140700136333078805) * (3328645993135501859623137091645782008866688185103018772578639501312373559459653382224372318387934394020738765905795652300870122753204474723482104370298880 : Int) = (-663844880013575169992719788465756088044360806540132384054623577577647276649292407199375488556733860347994259708142786694532485860955499355939863537317779 : Int) * 26888773292029902260873979606208892451728350595696099461121056240012692000747674014301419821875956875889957998315140700136333078805 * 60520836238827306538602492575377854706667057910963977683247990932952246535630061494988587607053352618558886652832648223652184050058263176790583715823616 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G028082P07LogY * q11EdgeS001G028082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G028082P07LogY) * q11EdgeS001G028082P07LogP6) / ((1 : Rat) - (q11EdgeS001G028082P07LogY ^ 2))))) = N3.frac (-663844880013575169992719788465756088044360806540132384054623577577647276649292407199375488556733860347994259708142786694532485860955499355939863537317779) (3328645993135501859623137091645782008866688185103018772578639501312373559459653382224372318387934394020738765905795652300870122753204474723482104370298880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G028082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3328645993135501859623137091645782008866688185103018772578639501312373559459653382224372318387934394020738765905795652300870122753204474723482104370298880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (317444419206190286600412091412141991507214373121549489267219495898473125406232202742039901579659881021570087996081891279303562426872680160854540288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-663844880013575169992719788465756088044360806540132384054623577577647276649292407199375488556733860347994259708142786694532485860955499355939863537317779 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 3328645993135501859623137091645782008866688185103018772578639501312373559459653382224372318387934394020738765905795652300870122753204474723482104370298880) * (317444419206190286600412091412141991507214373121549489267219495898473125406232202742039901579659881021570087996081891279303562426872680160854540288000000000000000000000 : Int) = (156726522942586613889286937347047392663014030229676498504342054140657101223371910933421666301834272044261096982534272989666331107412918770351113168213816440243501120221 : Int) * 3328645993135501859623137091645782008866688185103018772578639501312373559459653382224372318387934394020738765905795652300870122753204474723482104370298880 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G028082P07LogY * q11EdgeS001G028082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G028082P07LogY) * q11EdgeS001G028082P07LogP6) / ((1 : Rat) - (q11EdgeS001G028082P07LogY ^ 2))))) + ((q11EdgeS001G028082P07LogK : Rat) * L2.lo)) = N3.frac (156726522942586613889286937347047392663014030229676498504342054140657101223371910933421666301834272044261096982534272989666331107412918770351113168213816440243501120221) (317444419206190286600412091412141991507214373121549489267219495898473125406232202742039901579659881021570087996081891279303562426872680160854540288000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (26888773292029902260873979606208892451728350595696099461121056240012692000747674014301419821875956875889957998315140700136333078805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (60520836238827306538602492575377854706667057910963977683247990932952246535630061494988587607053352618558886652832648223652184050058263176790583715823616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3328645993135501859623137091645782008866688185103018772578639501312373559459653382224372318387934394020738765905795652300870122753204474723482104370298880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-5362533149080503594318769401257821896150093630749639903522920196527118650323323272100486670596481164104972056947209411365720395784 : Int) * 60520836238827306538602492575377854706667057910963977683247990932952246535630061494988587607053352618558886652832648223652184050058263176790583715823616 + (11286869053925218465767659693668205244645767341797034782425177375821289557398928872730092282416646589942171828964429437988947265228814712197 : Int) * 26888773292029902260873979606208892451728350595696099461121056240012692000747674014301419821875956875889957998315140700136333078805) * (3328645993135501859623137091645782008866688185103018772578639501312373559459653382224372318387934394020738765905795652300870122753204474723482104370298880 : Int) = (-663844880012333614396788014434521645478057303963221349647025903751580507137952065348061606380733550196928428583249147793346398622776715156764693918976109 : Int) * 26888773292029902260873979606208892451728350595696099461121056240012692000747674014301419821875956875889957998315140700136333078805 * 60520836238827306538602492575377854706667057910963977683247990932952246535630061494988587607053352618558886652832648223652184050058263176790583715823616 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G028082P07LogY * q11EdgeS001G028082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G028082P07LogY) * q11EdgeS001G028082P07LogP6) / ((1 : Rat) - (q11EdgeS001G028082P07LogY ^ 2))))) = N3.frac (-663844880012333614396788014434521645478057303963221349647025903751580507137952065348061606380733550196928428583249147793346398622776715156764693918976109) (3328645993135501859623137091645782008866688185103018772578639501312373559459653382224372318387934394020738765905795652300870122753204474723482104370298880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3328645993135501859623137091645782008866688185103018772578639501312373559459653382224372318387934394020738765905795652300870122753204474723482104370298880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (900713725228 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3328645993135501859623137091645782008866688185103018772578639501312373559459653382224372318387934394020738765905795652300870122753204474723482104370298880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-663844880012333614396788014434521645478057303963221349647025903751580507137952065348061606380733550196928428583249147793346398622776715156764693918976109 : Int) * 900713725228 + (1 : Int) * 3328645993135501859623137091645782008866688185103018772578639501312373559459653382224372318387934394020738765905795652300870122753204474723482104370298880) * (3328645993135501859623137091645782008866688185103018772578639501312373559459653382224372318387934394020738765905795652300870122753204474723482104370298880 : Int) = (-663844880008638049535385560429256678988904083111235604863520724054291606016421465707481380222669753895446080418428229377423929745697544170690119014615149 : Int) * 3328645993135501859623137091645782008866688185103018772578639501312373559459653382224372318387934394020738765905795652300870122753204474723482104370298880 * 900713725228 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G028082P07LogY * q11EdgeS001G028082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G028082P07LogY) * q11EdgeS001G028082P07LogP6) / ((1 : Rat) - (q11EdgeS001G028082P07LogY ^ 2))))) + ((q11EdgeS001G028082P07LogUp - q11EdgeS001G028082P07LogDown) / q11EdgeS001G028082P07LogDown)) = N3.frac (-663844880008638049535385560429256678988904083111235604863520724054291606016421465707481380222669753895446080418428229377423929745697544170690119014615149) (3328645993135501859623137091645782008866688185103018772578639501312373559459653382224372318387934394020738765905795652300870122753204474723482104370298880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G028082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3328645993135501859623137091645782008866688185103018772578639501312373559459653382224372318387934394020738765905795652300870122753204474723482104370298880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (317444419206190286600412091412141991507214373121549489267219495898473125406232202742039901579659881021570087996081891279303562426872680160854540288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-663844880008638049535385560429256678988904083111235604863520724054291606016421465707481380222669753895446080418428229377423929745697544170690119014615149 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 3328645993135501859623137091645782008866688185103018772578639501312373559459653382224372318387934394020738765905795652300870122753204474723482104370298880) * (317444419206190286600412091412141991507214373121549489267219495898473125406232202742039901579659881021570087996081891279303562426872680160854540288000000000000000000000 : Int) = (156726522943057454387320734995442445660133920492332000938116004880370645058577902773136334756340551020202998342865092282796184821513160511297941499727777705304258004259 : Int) * 3328645993135501859623137091645782008866688185103018772578639501312373559459653382224372318387934394020738765905795652300870122753204474723482104370298880 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G028082P07LogY * q11EdgeS001G028082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G028082P07LogY) * q11EdgeS001G028082P07LogP6) / ((1 : Rat) - (q11EdgeS001G028082P07LogY ^ 2))))) + ((q11EdgeS001G028082P07LogUp - q11EdgeS001G028082P07LogDown) / q11EdgeS001G028082P07LogDown)) + ((q11EdgeS001G028082P07LogK : Rat) * L2.hi)) = N3.frac (156726522943057454387320734995442445660133920492332000938116004880370645058577902773136334756340551020202998342865092282796184821513160511297941499727777705304258004259) (317444419206190286600412091412141991507214373121549489267219495898473125406232202742039901579659881021570087996081891279303562426872680160854540288000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (317444419206190286600412091412141991507214373121549489267219495898473125406232202742039901579659881021570087996081891279303562426872680160854540288000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (542843483552 : Int) * 317444419206190286600412091412141991507214373121549489267219495898473125406232202742039901579659881021570087996081891279303562426872680160854540288000000000000000000000 ≤ (156726522942586613889286937347047392663014030229676498504342054140657101223371910933421666301834272044261096982534272989666331107412918770351113168213816440243501120221 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 246267488524923589476784114492146563211836938617294397548882714991206698350881264830289148882570842101387547455102114726298061663018411542912473649401750499471178858496 rfl
  have hInt115 : (156726522942586613889286937347047392663014030229676498504342054140657101223371910933421666301834272044261096982534272989666331107412918770351113168213816440243501120221 : Int) * 1099511627776 < ((542843483552 : Int)+1) * 317444419206190286600412091412141991507214373121549489267219495898473125406232202742039901579659881021570087996081891279303562426872680160854540288000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71176930681266697123627976919995428295377434504255091718336780907266427055350937911750752697089038920182540540979776553005500763854268617942066638598249500528821141503 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G028082P07LogY * q11EdgeS001G028082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G028082P07LogY) * q11EdgeS001G028082P07LogP6) / ((1 : Rat) - (q11EdgeS001G028082P07LogY ^ 2))))) + ((q11EdgeS001G028082P07LogK : Rat) * L2.lo))) = N3.frac (542843483552) 1099511627776 := root129_rdn_cert (542843483552 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (317444419206190286600412091412141991507214373121549489267219495898473125406232202742039901579659881021570087996081891279303562426872680160854540288000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((542843483555 : Int)-1) * 317444419206190286600412091412141991507214373121549489267219495898473125406232202742039901579659881021570087996081891279303562426872680160854540288000000000000000000000 < (156726522943057454387320734995442445660133920492332000938116004880370645058577902773136334756340551020202998342865092282796184821513160511297941499727777705304258004259 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129073252528546396125805566436940562716251857656121635663321593395130431491664855144566344973897387560015206311849483098807056632820381468553102090166747606690230697983 rfl
  have hInt119 : (156726522943057454387320734995442445660133920492332000938116004880370645058577902773136334756340551020202998342865092282796184821513160511297941499727777705304258004259 : Int) * 1099511627776 ≤ (542843483555 : Int) * 317444419206190286600412091412141991507214373121549489267219495898473125406232202742039901579659881021570087996081891279303562426872680160854540288000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 188371166677643890474606524975201428790962515465427853603897902503342693914567347597473556605762493461554881684232408180496505794052298692301438197833252393309769302016 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G028082P07LogY * q11EdgeS001G028082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G028082P07LogY) * q11EdgeS001G028082P07LogP6) / ((1 : Rat) - (q11EdgeS001G028082P07LogY ^ 2))))) + ((q11EdgeS001G028082P07LogUp - q11EdgeS001G028082P07LogDown) / q11EdgeS001G028082P07LogDown)) + ((q11EdgeS001G028082P07LogK : Rat) * L2.hi))) = N3.frac (542843483555) 1099511627776 := root129_rup_cert (542843483555 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G028082P07LogPositive.lo = N3.frac (16963858861) (34359738368) := rfl
  have hBridge122 : q11EdgeS001G028082P07LogPositive.hi = N3.frac (542843483555) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (542843483552 : Int) * 34359738368 = (16963858861 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G028082P07LogY * q11EdgeS001G028082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G028082P07LogY) * q11EdgeS001G028082P07LogP6) / ((1 : Rat) - (q11EdgeS001G028082P07LogY ^ 2))))) + ((q11EdgeS001G028082P07LogK : Rat) * L2.lo))) = q11EdgeS001G028082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (542843483555 : Int) * 1099511627776 = (542843483555 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G028082P07LogY * q11EdgeS001G028082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G028082P07LogY) * q11EdgeS001G028082P07LogP6) / ((1 : Rat) - (q11EdgeS001G028082P07LogY ^ 2))))) + ((q11EdgeS001G028082P07LogUp - q11EdgeS001G028082P07LogDown) / q11EdgeS001G028082P07LogDown)) + ((q11EdgeS001G028082P07LogK : Rat) * L2.hi))) = q11EdgeS001G028082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G028082P07LogValue : QI := ⟨((16963858861 : Rat) / 34359738368), ((542843483555 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G028082P07LogValue_exact : logI q11EdgeS001G028082P07LogArgument = q11EdgeS001G028082P07LogValue := by
  refine q11LogI082_exact q11EdgeS001G028082P07LogArgument q11EdgeS001G028082P07LogK q11EdgeS001G028082P07LogPositive q11EdgeS001G028082P07LogValue q11EdgeS001G028082P07LogK_exact q11EdgeS001G028082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P07LogArgument = N3.frac (643540198875962745566494804163137044952249) (392788469736137350420009085877109594140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (392788469736137350420009085877109594140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 392788469736137350420009085877109594140624 rfl
  have hInt7 : (0 : Int) * 392788469736137350420009085877109594140625 < (643540198875962745566494804163137044952249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 643540198875962745566494804163137044952248 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G028082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G028082P07LogPositive.lo = N3.frac (16963858861) (34359738368) := rfl
  have hBridge10 : q11EdgeS001G028082P07LogPositive.hi = N3.frac (542843483555) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G028082P07LogValue.lo = N3.frac (16963858861) (34359738368) := rfl
  have hBridge12 : q11EdgeS001G028082P07LogValue.hi = N3.frac (542843483555) (1099511627776) := rfl
  have hInt13 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (16963858861 : Int) * 34359738368 = (16963858861 : Int) * 34359738368 := rfl
  have hBridge16 : q11EdgeS001G028082P07LogPositive.lo = q11EdgeS001G028082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (542843483555 : Int) * 1099511627776 = (542843483555 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G028082P07LogPositive.hi = q11EdgeS001G028082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G028082P07AtanMagnitude : Rat := ((18573743308284896449 : Rat) / 1750360068750000000)
def q11EdgeS001G028082P07AtanReduced : Rat := ((1750360068750000000 : Rat) / 18573743308284896449)
def q11EdgeS001G028082P07AtanRatio : Rat := ((1750360068750000000 : Rat) / 18573743308284896449)
def q11EdgeS001G028082P07AtanDown : Rat := ((51808114725 : Rat) / 549755813888)
def q11EdgeS001G028082P07AtanUp : Rat := ((103616229451 : Rat) / 1099511627776)
def q11EdgeS001G028082P07AtanIndex : Nat := 0
theorem q11EdgeS001G028082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G028082P07AtanArgument = q11EdgeS001G028082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS001G028082P07AtanArgument = N3.frac (18573743308284896449) (1750360068750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1750360068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1750360068749999999 rfl
  have hInt5 : (0 : Int) * 1750360068750000000 ≤ (18573743308284896449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18573743308284896449 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G028082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G028082P07AtanMagnitude = N3.frac (18573743308284896449) (1750360068750000000) := rfl
  have hInt8 : (1750360068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1750360068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (18573743308284896449 : Int) * 1750360068750000000 = (18573743308284896449 : Int) * 1750360068750000000 := rfl
  have hBridge11 : q11EdgeS001G028082P07AtanArgument = q11EdgeS001G028082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G028082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS001G028082P07AtanMagnitude = q11EdgeS001G028082P07AtanReduced := by
  have hBridge1 : q11EdgeS001G028082P07AtanMagnitude = N3.frac (18573743308284896449) (1750360068750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1750360068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1750360068749999999 rfl
  have hInt5 : (1 : Int) * 1750360068750000000 < (18573743308284896449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16823383239534896448 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G028082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1750360068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18573743308284896449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (18573743308284896449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1750360068750000000 * (18573743308284896449 : Int) = (1750360068750000000 : Int) * 1 * (18573743308284896449 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G028082P07AtanMagnitude) = N3.frac (1750360068750000000) (18573743308284896449) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G028082P07AtanReduced = N3.frac (1750360068750000000) (18573743308284896449) := rfl
  have hInt14 : (18573743308284896449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (18573743308284896449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1750360068750000000 : Int) * 18573743308284896449 = (1750360068750000000 : Int) * 18573743308284896449 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G028082P07AtanMagnitude) = q11EdgeS001G028082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G028082P07AtanIndex_exact : atIdx q11EdgeS001G028082P07AtanReduced = q11EdgeS001G028082P07AtanIndex := by
  have hBridge1 : q11EdgeS001G028082P07AtanReduced = N3.frac (1750360068750000000) (18573743308284896449) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (18573743308284896449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18573743308284896448 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1750360068750000000 : Int) * 8 < (1 : Int) * 18573743308284896449 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4570862758284896448 rfl
  have hBridge13 : q11EdgeS001G028082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G028082P07AtanIndex]
theorem q11EdgeS001G028082P07AtanRatio_exact : (q11EdgeS001G028082P07AtanReduced - (q11EdgeS001G028082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS001G028082P07AtanReduced * ((q11EdgeS001G028082P07AtanIndex : Rat) / 4)) = q11EdgeS001G028082P07AtanRatio := by
  have hBridge1 : q11EdgeS001G028082P07AtanReduced = N3.frac (1750360068750000000) (18573743308284896449) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G028082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G028082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G028082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G028082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (18573743308284896449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18573743308284896449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1750360068750000000 : Int) * 1 - (0 : Int) * 18573743308284896449) * (18573743308284896449 : Int) = (1750360068750000000 : Int) * 18573743308284896449 * 1 := rfl
  have hBridge16 : (q11EdgeS001G028082P07AtanReduced - ((q11EdgeS001G028082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (1750360068750000000) (18573743308284896449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (18573743308284896449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1750360068750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 18573743308284896449 * 1 := rfl
  have hBridge22 : (q11EdgeS001G028082P07AtanReduced * ((q11EdgeS001G028082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G028082P07AtanReduced * ((q11EdgeS001G028082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (18573743308284896449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18573743308284896449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1750360068750000000 : Int) * 1 * (18573743308284896449 : Int) = (1750360068750000000 : Int) * 18573743308284896449 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G028082P07AtanReduced - ((q11EdgeS001G028082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G028082P07AtanReduced * ((q11EdgeS001G028082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1750360068750000000) (18573743308284896449) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G028082P07AtanRatio = N3.frac (1750360068750000000) (18573743308284896449) := rfl
  have hInt35 : (18573743308284896449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (18573743308284896449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1750360068750000000 : Int) * 18573743308284896449 = (1750360068750000000 : Int) * 18573743308284896449 := rfl
  have hBridge38 : ((q11EdgeS001G028082P07AtanReduced - ((q11EdgeS001G028082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G028082P07AtanReduced * ((q11EdgeS001G028082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G028082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G028082P07AtanDown_exact : rdn q11EdgeS001G028082P07AtanRatio = q11EdgeS001G028082P07AtanDown := by
  have hBridge1 : q11EdgeS001G028082P07AtanRatio = N3.frac (1750360068750000000) (18573743308284896449) := rfl
  have hInt2 : 0 < (18573743308284896449 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (103616229450 : Int) * 18573743308284896449 ≤ (1750360068750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8773853170925776950 rfl
  have hInt4 : (1750360068750000000 : Int) * 1099511627776 < ((103616229450 : Int)+1) * 18573743308284896449 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9799890137359119498 rfl
  have hBridge5 : (rdn q11EdgeS001G028082P07AtanRatio) = N3.frac (103616229450) 1099511627776 := root129_rdn_cert (103616229450 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G028082P07AtanDown = N3.frac (51808114725) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (103616229450 : Int) * 549755813888 = (51808114725 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G028082P07AtanRatio) = q11EdgeS001G028082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G028082P07AtanUp_exact : rup q11EdgeS001G028082P07AtanRatio = q11EdgeS001G028082P07AtanUp := by
  have hBridge1 : q11EdgeS001G028082P07AtanRatio = N3.frac (1750360068750000000) (18573743308284896449) := rfl
  have hInt2 : 0 < (18573743308284896449 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((103616229451 : Int)-1) * 18573743308284896449 < (1750360068750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8773853170925776949 rfl
  have hInt4 : (1750360068750000000 : Int) * 1099511627776 ≤ (103616229451 : Int) * 18573743308284896449 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9799890137359119499 rfl
  have hBridge5 : (rup q11EdgeS001G028082P07AtanRatio) = N3.frac (103616229451) 1099511627776 := root129_rup_cert (103616229451 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G028082P07AtanUp = N3.frac (103616229451) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (103616229451 : Int) * 1099511627776 = (103616229451 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G028082P07AtanRatio) = q11EdgeS001G028082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G028082P07AtanH0 : Rat := ((193601320946209912505278405626792922782873274804328758615898891383030918153271617805315460641633948177527196761592789873 : Rat) / (77 * 2 ^ 390))
def q11EdgeS001G028082P07AtanH1 : Rat := ((639063026698398963463359762288945950033413388829876629193847609856388508286644904261281377766517 : Rat) / (231 * 2 ^ 312))
def q11EdgeS001G028082P07AtanH2 : Rat := ((2112345755596937854100322842178793244059990413623804915906939289295836293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS001G028082P07AtanH3 : Rat := ((997892422407656832332041882506004822892310187671 : Rat) / (77 * 2 ^ 156))
def q11EdgeS001G028082P07AtanH4 : Rat := ((3300389277178001374011359 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G028082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G028082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G028082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G028082P07AtanP1 : Rat := ((2684080751358761825625 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G028082P07AtanP2 : Rat := ((7204289479814615421836072136275782906640625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G028082P07AtanP3 : Rat := ((19336894719986836348327219313720466456258425301171934560791015625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G028082P07AtanP4 : Rat := ((51901786908967542067593120993606515825854536989220814163886938067845151684722900390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G028082P07AtanP5 : Rat := ((139308587203483948772070358034991938433710818429364110051779040043917239532951394435583175525760650634765625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G028082P07AtanP6 : Rat := ((373915497411854790106945549241251985049681392711347957223257297917166118952716797054409375500247753515167055697500705718994140625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G028082P07AtanH6_exact : hsum (-q11EdgeS001G028082P07AtanDown ^ 2) 6 0 = q11EdgeS001G028082P07AtanH6 := by
  have hBridge1 : q11EdgeS001G028082P07AtanDown = N3.frac (51808114725) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51808114725 : Int) * (51808114725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2684080751358761825625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G028082P07AtanDown * q11EdgeS001G028082P07AtanDown) = N3.frac (2684080751358761825625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P07AtanDown ^ 2) = (q11EdgeS001G028082P07AtanDown * q11EdgeS001G028082P07AtanDown) := pow_two q11EdgeS001G028082P07AtanDown
  have hBridge8 : (q11EdgeS001G028082P07AtanDown ^ 2) = N3.frac (2684080751358761825625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P07AtanDown ^ 2)) = N3.frac (-2684080751358761825625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2684080751358761825625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G028082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G028082P07AtanH5_exact : hsum (-q11EdgeS001G028082P07AtanDown ^ 2) 5 1 = q11EdgeS001G028082P07AtanH5 := by
  have hBridge1 : q11EdgeS001G028082P07AtanDown = N3.frac (51808114725) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51808114725 : Int) * (51808114725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2684080751358761825625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G028082P07AtanDown * q11EdgeS001G028082P07AtanDown) = N3.frac (2684080751358761825625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P07AtanDown ^ 2) = (q11EdgeS001G028082P07AtanDown * q11EdgeS001G028082P07AtanDown) := pow_two q11EdgeS001G028082P07AtanDown
  have hBridge8 : (q11EdgeS001G028082P07AtanDown ^ 2) = N3.frac (2684080751358761825625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P07AtanDown ^ 2)) = N3.frac (-2684080751358761825625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2684080751358761825625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2684080751358761825625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G028082P07AtanDown ^ 2)) * q11EdgeS001G028082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G028082P07AtanDown ^ 2)) * q11EdgeS001G028082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G028082P07AtanDown ^ 2)) * q11EdgeS001G028082P07AtanH6)) = q11EdgeS001G028082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082P07AtanDown ^ 2) 5 0 q11EdgeS001G028082P07AtanH6 q11EdgeS001G028082P07AtanH5 q11EdgeS001G028082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_896c4461040f5f3d : q11EdgeS001G028082P07AtanH4 = N3.frac (3300389277178001374011359) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G028082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P07AtanH4_exact : hsum (-q11EdgeS001G028082P07AtanDown ^ 2) 4 2 = q11EdgeS001G028082P07AtanH4 := by
  have hBridge1 : q11EdgeS001G028082P07AtanDown = N3.frac (51808114725) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51808114725 : Int) * (51808114725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2684080751358761825625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G028082P07AtanDown * q11EdgeS001G028082P07AtanDown) = N3.frac (2684080751358761825625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P07AtanDown ^ 2) = (q11EdgeS001G028082P07AtanDown * q11EdgeS001G028082P07AtanDown) := pow_two q11EdgeS001G028082P07AtanDown
  have hBridge8 : (q11EdgeS001G028082P07AtanDown ^ 2) = N3.frac (2684080751358761825625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P07AtanDown ^ 2)) = N3.frac (-2684080751358761825625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2684080751358761825625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P07AtanH4 = N3.frac (3300389277178001374011359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_896c4461040f5f3d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2684080751358761825625 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2684080751358761825625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G028082P07AtanDown ^ 2)) * q11EdgeS001G028082P07AtanH5) = N3.frac (-2684080751358761825625) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2684080751358761825625 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3300389277178001374011359 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G028082P07AtanDown ^ 2)) * q11EdgeS001G028082P07AtanH5)) = N3.frac (3300389277178001374011359) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3300389277178001374011359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3300389277178001374011359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G028082P07AtanDown ^ 2)) * q11EdgeS001G028082P07AtanH5)) = q11EdgeS001G028082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082P07AtanDown ^ 2) 4 1 q11EdgeS001G028082P07AtanH5 q11EdgeS001G028082P07AtanH4 q11EdgeS001G028082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_46533dd72bc5bd45 : q11EdgeS001G028082P07AtanH3 = N3.frac (997892422407656832332041882506004822892310187671) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G028082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P07AtanH3_exact : hsum (-q11EdgeS001G028082P07AtanDown ^ 2) 3 3 = q11EdgeS001G028082P07AtanH3 := by
  have hBridge1 : q11EdgeS001G028082P07AtanDown = N3.frac (51808114725) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51808114725 : Int) * (51808114725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2684080751358761825625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G028082P07AtanDown * q11EdgeS001G028082P07AtanDown) = N3.frac (2684080751358761825625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P07AtanDown ^ 2) = (q11EdgeS001G028082P07AtanDown * q11EdgeS001G028082P07AtanDown) := pow_two q11EdgeS001G028082P07AtanDown
  have hBridge8 : (q11EdgeS001G028082P07AtanDown ^ 2) = N3.frac (2684080751358761825625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P07AtanDown ^ 2)) = N3.frac (-2684080751358761825625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2684080751358761825625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P07AtanH3 = N3.frac (997892422407656832332041882506004822892310187671) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_46533dd72bc5bd45
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082P07AtanH4 = N3.frac (3300389277178001374011359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_896c4461040f5f3d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2684080751358761825625 : Int) * (3300389277178001374011359 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-984279036762703418998777140919964731591919375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082P07AtanDown ^ 2)) * q11EdgeS001G028082P07AtanH4) = N3.frac (-984279036762703418998777140919964731591919375) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-984279036762703418998777140919964731591919375 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (997892422407656832332041882506004822892310187671 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G028082P07AtanDown ^ 2)) * q11EdgeS001G028082P07AtanH4)) = N3.frac (997892422407656832332041882506004822892310187671) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (997892422407656832332041882506004822892310187671 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (997892422407656832332041882506004822892310187671 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G028082P07AtanDown ^ 2)) * q11EdgeS001G028082P07AtanH4)) = q11EdgeS001G028082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082P07AtanDown ^ 2) 3 2 q11EdgeS001G028082P07AtanH4 q11EdgeS001G028082P07AtanH3 q11EdgeS001G028082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_cffa6a7075fc53dc : q11EdgeS001G028082P07AtanH2 = N3.frac (2112345755596937854100322842178793244059990413623804915906939289295836293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G028082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P07AtanH2_exact : hsum (-q11EdgeS001G028082P07AtanDown ^ 2) 2 4 = q11EdgeS001G028082P07AtanH2 := by
  have hBridge1 : q11EdgeS001G028082P07AtanDown = N3.frac (51808114725) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51808114725 : Int) * (51808114725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2684080751358761825625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G028082P07AtanDown * q11EdgeS001G028082P07AtanDown) = N3.frac (2684080751358761825625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P07AtanDown ^ 2) = (q11EdgeS001G028082P07AtanDown * q11EdgeS001G028082P07AtanDown) := pow_two q11EdgeS001G028082P07AtanDown
  have hBridge8 : (q11EdgeS001G028082P07AtanDown ^ 2) = N3.frac (2684080751358761825625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P07AtanDown ^ 2)) = N3.frac (-2684080751358761825625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2684080751358761825625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P07AtanH2 = N3.frac (2112345755596937854100322842178793244059990413623804915906939289295836293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_cffa6a7075fc53dc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082P07AtanH3 = N3.frac (997892422407656832332041882506004822892310187671) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_46533dd72bc5bd45
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2684080751358761825625 : Int) * (997892422407656832332041882506004822892310187671 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-2678423842911158485916392680506119058990229960934828616623634326869375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082P07AtanDown ^ 2)) * q11EdgeS001G028082P07AtanH3) = N3.frac (-2678423842911158485916392680506119058990229960934828616623634326869375) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-2678423842911158485916392680506119058990229960934828616623634326869375 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2112345755596937854100322842178793244059990413623804915906939289295836293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G028082P07AtanDown ^ 2)) * q11EdgeS001G028082P07AtanH3)) = N3.frac (2112345755596937854100322842178793244059990413623804915906939289295836293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2112345755596937854100322842178793244059990413623804915906939289295836293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2112345755596937854100322842178793244059990413623804915906939289295836293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G028082P07AtanDown ^ 2)) * q11EdgeS001G028082P07AtanH3)) = q11EdgeS001G028082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082P07AtanDown ^ 2) 2 3 q11EdgeS001G028082P07AtanH3 q11EdgeS001G028082P07AtanH2 q11EdgeS001G028082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_82bf0ddcc93f83e5 : q11EdgeS001G028082P07AtanH1 = N3.frac (639063026698398963463359762288945950033413388829876629193847609856388508286644904261281377766517) (((231 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G028082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P07AtanH1_exact : hsum (-q11EdgeS001G028082P07AtanDown ^ 2) 1 5 = q11EdgeS001G028082P07AtanH1 := by
  have hBridge1 : q11EdgeS001G028082P07AtanDown = N3.frac (51808114725) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51808114725 : Int) * (51808114725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2684080751358761825625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G028082P07AtanDown * q11EdgeS001G028082P07AtanDown) = N3.frac (2684080751358761825625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P07AtanDown ^ 2) = (q11EdgeS001G028082P07AtanDown * q11EdgeS001G028082P07AtanDown) := pow_two q11EdgeS001G028082P07AtanDown
  have hBridge8 : (q11EdgeS001G028082P07AtanDown ^ 2) = N3.frac (2684080751358761825625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P07AtanDown ^ 2)) = N3.frac (-2684080751358761825625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2684080751358761825625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P07AtanH1 = N3.frac (639063026698398963463359762288945950033413388829876629193847609856388508286644904261281377766517) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_82bf0ddcc93f83e5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082P07AtanH2 = N3.frac (2112345755596937854100322842178793244059990413623804915906939289295836293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_cffa6a7075fc53dc
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2684080751358761825625 : Int) * (2112345755596937854100322842178793244059990413623804915906939289295836293 : Int) * (((77 * 2 ^ 312 : Nat) : Int) : Int) = (-1133941316562424085672620089954882312310443595070112255595332915462839536104462058437562481625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082P07AtanDown ^ 2)) * q11EdgeS001G028082P07AtanH2) = N3.frac (-1133941316562424085672620089954882312310443595070112255595332915462839536104462058437562481625) (((77 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 312 : Nat) : Int) + (-1133941316562424085672620089954882312310443595070112255595332915462839536104462058437562481625 : Int) * 3) * (((231 * 2 ^ 312 : Nat) : Int) : Int) = (639063026698398963463359762288945950033413388829876629193847609856388508286644904261281377766517 : Int) * 3 * ((77 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G028082P07AtanDown ^ 2)) * q11EdgeS001G028082P07AtanH2)) = N3.frac (639063026698398963463359762288945950033413388829876629193847609856388508286644904261281377766517) (((231 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (639063026698398963463359762288945950033413388829876629193847609856388508286644904261281377766517 : Int) * ((231 * 2 ^ 312 : Nat) : Int) = (639063026698398963463359762288945950033413388829876629193847609856388508286644904261281377766517 : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G028082P07AtanDown ^ 2)) * q11EdgeS001G028082P07AtanH2)) = q11EdgeS001G028082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082P07AtanDown ^ 2) 1 4 q11EdgeS001G028082P07AtanH2 q11EdgeS001G028082P07AtanH1 q11EdgeS001G028082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8e00874b2e32d76c : q11EdgeS001G028082P07AtanH0 = N3.frac (193601320946209912505278405626792922782873274804328758615898891383030918153271617805315460641633948177527196761592789873) (((77 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G028082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P07AtanH0_exact : hsum (-q11EdgeS001G028082P07AtanDown ^ 2) 0 6 = q11EdgeS001G028082P07AtanH0 := by
  have hBridge1 : q11EdgeS001G028082P07AtanDown = N3.frac (51808114725) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51808114725 : Int) * (51808114725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2684080751358761825625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G028082P07AtanDown * q11EdgeS001G028082P07AtanDown) = N3.frac (2684080751358761825625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P07AtanDown ^ 2) = (q11EdgeS001G028082P07AtanDown * q11EdgeS001G028082P07AtanDown) := pow_two q11EdgeS001G028082P07AtanDown
  have hBridge8 : (q11EdgeS001G028082P07AtanDown ^ 2) = N3.frac (2684080751358761825625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P07AtanDown ^ 2)) = N3.frac (-2684080751358761825625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2684080751358761825625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P07AtanH0 = N3.frac (193601320946209912505278405626792922782873274804328758615898891383030918153271617805315460641633948177527196761592789873) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8e00874b2e32d76c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082P07AtanH1 = N3.frac (639063026698398963463359762288945950033413388829876629193847609856388508286644904261281377766517) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_82bf0ddcc93f83e5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2684080751358761825625 : Int) * (639063026698398963463359762288945950033413388829876629193847609856388508286644904261281377766517 : Int) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (-571765589622081052832703986714806048559680320524962563750298513091998736666636087734043462438916100367865974639199375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082P07AtanDown ^ 2)) * q11EdgeS001G028082P07AtanH1) = N3.frac (-571765589622081052832703986714806048559680320524962563750298513091998736666636087734043462438916100367865974639199375) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 390 : Nat) : Int) + (-571765589622081052832703986714806048559680320524962563750298513091998736666636087734043462438916100367865974639199375 : Int) * 1) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (193601320946209912505278405626792922782873274804328758615898891383030918153271617805315460641633948177527196761592789873 : Int) * 1 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G028082P07AtanDown ^ 2)) * q11EdgeS001G028082P07AtanH1)) = N3.frac (193601320946209912505278405626792922782873274804328758615898891383030918153271617805315460641633948177527196761592789873) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (193601320946209912505278405626792922782873274804328758615898891383030918153271617805315460641633948177527196761592789873 : Int) * ((77 * 2 ^ 390 : Nat) : Int) = (193601320946209912505278405626792922782873274804328758615898891383030918153271617805315460641633948177527196761592789873 : Int) * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G028082P07AtanDown ^ 2)) * q11EdgeS001G028082P07AtanH1)) = q11EdgeS001G028082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082P07AtanDown ^ 2) 0 5 q11EdgeS001G028082P07AtanH1 q11EdgeS001G028082P07AtanH0 q11EdgeS001G028082P07AtanH1_exact hBridge33
theorem q11EdgeS001G028082P07AtanP0_exact : (q11EdgeS001G028082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G028082P07AtanP0 := by
  have hBridge1 : q11EdgeS001G028082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G028082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_beaa8236c27fedaa : q11EdgeS001G028082P07AtanP1 = N3.frac (2684080751358761825625) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G028082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P07AtanP1_exact : (q11EdgeS001G028082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G028082P07AtanP1 := by
  have hBridge1 : q11EdgeS001G028082P07AtanP1 = N3.frac (2684080751358761825625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_beaa8236c27fedaa
  have hBridge2 : q11EdgeS001G028082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G028082P07AtanDown = N3.frac (51808114725) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51808114725 : Int) * (51808114725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2684080751358761825625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G028082P07AtanDown * q11EdgeS001G028082P07AtanDown) = N3.frac (2684080751358761825625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P07AtanDown ^ 2) = (q11EdgeS001G028082P07AtanDown * q11EdgeS001G028082P07AtanDown) := pow_two q11EdgeS001G028082P07AtanDown
  have hBridge10 : (q11EdgeS001G028082P07AtanDown ^ 2) = N3.frac (2684080751358761825625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2684080751358761825625 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2684080751358761825625 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P07AtanP0 * (q11EdgeS001G028082P07AtanDown ^ 2)) = N3.frac (2684080751358761825625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2684080751358761825625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2684080751358761825625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082P07AtanP0 * (q11EdgeS001G028082P07AtanDown ^ 2)) = q11EdgeS001G028082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P07AtanDown ^ 2) 0 q11EdgeS001G028082P07AtanP0 q11EdgeS001G028082P07AtanP1 q11EdgeS001G028082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f04aa21128d7dc97 : q11EdgeS001G028082P07AtanP2 = N3.frac (7204289479814615421836072136275782906640625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G028082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P07AtanP2_exact : (q11EdgeS001G028082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G028082P07AtanP2 := by
  have hBridge1 : q11EdgeS001G028082P07AtanP2 = N3.frac (7204289479814615421836072136275782906640625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f04aa21128d7dc97
  have hBridge2 : q11EdgeS001G028082P07AtanP1 = N3.frac (2684080751358761825625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_beaa8236c27fedaa
  have hBridge3 : q11EdgeS001G028082P07AtanDown = N3.frac (51808114725) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51808114725 : Int) * (51808114725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2684080751358761825625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G028082P07AtanDown * q11EdgeS001G028082P07AtanDown) = N3.frac (2684080751358761825625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P07AtanDown ^ 2) = (q11EdgeS001G028082P07AtanDown * q11EdgeS001G028082P07AtanDown) := pow_two q11EdgeS001G028082P07AtanDown
  have hBridge10 : (q11EdgeS001G028082P07AtanDown ^ 2) = N3.frac (2684080751358761825625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2684080751358761825625 : Int) * (2684080751358761825625 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (7204289479814615421836072136275782906640625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P07AtanP1 * (q11EdgeS001G028082P07AtanDown ^ 2)) = N3.frac (7204289479814615421836072136275782906640625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7204289479814615421836072136275782906640625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (7204289479814615421836072136275782906640625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082P07AtanP1 * (q11EdgeS001G028082P07AtanDown ^ 2)) = q11EdgeS001G028082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P07AtanDown ^ 2) 1 q11EdgeS001G028082P07AtanP1 q11EdgeS001G028082P07AtanP2 q11EdgeS001G028082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_db2833f55b99bfaf : q11EdgeS001G028082P07AtanP3 = N3.frac (19336894719986836348327219313720466456258425301171934560791015625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G028082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P07AtanP3_exact : (q11EdgeS001G028082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G028082P07AtanP3 := by
  have hBridge1 : q11EdgeS001G028082P07AtanP3 = N3.frac (19336894719986836348327219313720466456258425301171934560791015625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_db2833f55b99bfaf
  have hBridge2 : q11EdgeS001G028082P07AtanP2 = N3.frac (7204289479814615421836072136275782906640625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f04aa21128d7dc97
  have hBridge3 : q11EdgeS001G028082P07AtanDown = N3.frac (51808114725) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51808114725 : Int) * (51808114725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2684080751358761825625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G028082P07AtanDown * q11EdgeS001G028082P07AtanDown) = N3.frac (2684080751358761825625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P07AtanDown ^ 2) = (q11EdgeS001G028082P07AtanDown * q11EdgeS001G028082P07AtanDown) := pow_two q11EdgeS001G028082P07AtanDown
  have hBridge10 : (q11EdgeS001G028082P07AtanDown ^ 2) = N3.frac (2684080751358761825625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7204289479814615421836072136275782906640625 : Int) * (2684080751358761825625 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (19336894719986836348327219313720466456258425301171934560791015625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P07AtanP2 * (q11EdgeS001G028082P07AtanDown ^ 2)) = N3.frac (19336894719986836348327219313720466456258425301171934560791015625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19336894719986836348327219313720466456258425301171934560791015625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (19336894719986836348327219313720466456258425301171934560791015625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082P07AtanP2 * (q11EdgeS001G028082P07AtanDown ^ 2)) = q11EdgeS001G028082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P07AtanDown ^ 2) 2 q11EdgeS001G028082P07AtanP2 q11EdgeS001G028082P07AtanP3 q11EdgeS001G028082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_327911e4309ae2df : q11EdgeS001G028082P07AtanP4 = N3.frac (51901786908967542067593120993606515825854536989220814163886938067845151684722900390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G028082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P07AtanP4_exact : (q11EdgeS001G028082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G028082P07AtanP4 := by
  have hBridge1 : q11EdgeS001G028082P07AtanP4 = N3.frac (51901786908967542067593120993606515825854536989220814163886938067845151684722900390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_327911e4309ae2df
  have hBridge2 : q11EdgeS001G028082P07AtanP3 = N3.frac (19336894719986836348327219313720466456258425301171934560791015625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_db2833f55b99bfaf
  have hBridge3 : q11EdgeS001G028082P07AtanDown = N3.frac (51808114725) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51808114725 : Int) * (51808114725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2684080751358761825625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G028082P07AtanDown * q11EdgeS001G028082P07AtanDown) = N3.frac (2684080751358761825625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P07AtanDown ^ 2) = (q11EdgeS001G028082P07AtanDown * q11EdgeS001G028082P07AtanDown) := pow_two q11EdgeS001G028082P07AtanDown
  have hBridge10 : (q11EdgeS001G028082P07AtanDown ^ 2) = N3.frac (2684080751358761825625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19336894719986836348327219313720466456258425301171934560791015625 : Int) * (2684080751358761825625 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (51901786908967542067593120993606515825854536989220814163886938067845151684722900390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P07AtanP3 * (q11EdgeS001G028082P07AtanDown ^ 2)) = N3.frac (51901786908967542067593120993606515825854536989220814163886938067845151684722900390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51901786908967542067593120993606515825854536989220814163886938067845151684722900390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (51901786908967542067593120993606515825854536989220814163886938067845151684722900390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082P07AtanP3 * (q11EdgeS001G028082P07AtanDown ^ 2)) = q11EdgeS001G028082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P07AtanDown ^ 2) 3 q11EdgeS001G028082P07AtanP3 q11EdgeS001G028082P07AtanP4 q11EdgeS001G028082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_911f69a18acca903 : q11EdgeS001G028082P07AtanP5 = N3.frac (139308587203483948772070358034991938433710818429364110051779040043917239532951394435583175525760650634765625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G028082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P07AtanP5_exact : (q11EdgeS001G028082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G028082P07AtanP5 := by
  have hBridge1 : q11EdgeS001G028082P07AtanP5 = N3.frac (139308587203483948772070358034991938433710818429364110051779040043917239532951394435583175525760650634765625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_911f69a18acca903
  have hBridge2 : q11EdgeS001G028082P07AtanP4 = N3.frac (51901786908967542067593120993606515825854536989220814163886938067845151684722900390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_327911e4309ae2df
  have hBridge3 : q11EdgeS001G028082P07AtanDown = N3.frac (51808114725) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51808114725 : Int) * (51808114725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2684080751358761825625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G028082P07AtanDown * q11EdgeS001G028082P07AtanDown) = N3.frac (2684080751358761825625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P07AtanDown ^ 2) = (q11EdgeS001G028082P07AtanDown * q11EdgeS001G028082P07AtanDown) := pow_two q11EdgeS001G028082P07AtanDown
  have hBridge10 : (q11EdgeS001G028082P07AtanDown ^ 2) = N3.frac (2684080751358761825625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (51901786908967542067593120993606515825854536989220814163886938067845151684722900390625 : Int) * (2684080751358761825625 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (139308587203483948772070358034991938433710818429364110051779040043917239532951394435583175525760650634765625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P07AtanP4 * (q11EdgeS001G028082P07AtanDown ^ 2)) = N3.frac (139308587203483948772070358034991938433710818429364110051779040043917239532951394435583175525760650634765625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (139308587203483948772070358034991938433710818429364110051779040043917239532951394435583175525760650634765625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (139308587203483948772070358034991938433710818429364110051779040043917239532951394435583175525760650634765625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082P07AtanP4 * (q11EdgeS001G028082P07AtanDown ^ 2)) = q11EdgeS001G028082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P07AtanDown ^ 2) 4 q11EdgeS001G028082P07AtanP4 q11EdgeS001G028082P07AtanP5 q11EdgeS001G028082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0c837a775019ee09 : q11EdgeS001G028082P07AtanP6 = N3.frac (373915497411854790106945549241251985049681392711347957223257297917166118952716797054409375500247753515167055697500705718994140625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G028082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P07AtanP6_exact : (q11EdgeS001G028082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G028082P07AtanP6 := by
  have hBridge1 : q11EdgeS001G028082P07AtanP6 = N3.frac (373915497411854790106945549241251985049681392711347957223257297917166118952716797054409375500247753515167055697500705718994140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0c837a775019ee09
  have hBridge2 : q11EdgeS001G028082P07AtanP5 = N3.frac (139308587203483948772070358034991938433710818429364110051779040043917239532951394435583175525760650634765625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_911f69a18acca903
  have hBridge3 : q11EdgeS001G028082P07AtanDown = N3.frac (51808114725) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51808114725 : Int) * (51808114725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2684080751358761825625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G028082P07AtanDown * q11EdgeS001G028082P07AtanDown) = N3.frac (2684080751358761825625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P07AtanDown ^ 2) = (q11EdgeS001G028082P07AtanDown * q11EdgeS001G028082P07AtanDown) := pow_two q11EdgeS001G028082P07AtanDown
  have hBridge10 : (q11EdgeS001G028082P07AtanDown ^ 2) = N3.frac (2684080751358761825625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (139308587203483948772070358034991938433710818429364110051779040043917239532951394435583175525760650634765625 : Int) * (2684080751358761825625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (373915497411854790106945549241251985049681392711347957223257297917166118952716797054409375500247753515167055697500705718994140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P07AtanP5 * (q11EdgeS001G028082P07AtanDown ^ 2)) = N3.frac (373915497411854790106945549241251985049681392711347957223257297917166118952716797054409375500247753515167055697500705718994140625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (373915497411854790106945549241251985049681392711347957223257297917166118952716797054409375500247753515167055697500705718994140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (373915497411854790106945549241251985049681392711347957223257297917166118952716797054409375500247753515167055697500705718994140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082P07AtanP5 * (q11EdgeS001G028082P07AtanDown ^ 2)) = q11EdgeS001G028082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P07AtanDown ^ 2) 5 q11EdgeS001G028082P07AtanP5 q11EdgeS001G028082P07AtanP6 q11EdgeS001G028082P07AtanP5_exact hBridge19
def q11EdgeS001G028082P07AtanSeries : QI := ⟨((39408428711221265577580225059651343543708907698126502342876280504460318629840009762412292585187748025058541985070411358690699382874269529251116088015688975 : Rat) / (1001 * 2 ^ 507)), ((39408428711605702737460858497514398568404784319164800999786441391502060828926994443568764296478538245689683270744918884394297324397062284714559700514663153 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS001G028082P07AtanShifted : QI := ⟨((39408428711221265577580225059651343543708907698126502342876280504460318629840009762412292585187748025058541985070411358690699382874269529251116088015688975 : Rat) / (1001 * 2 ^ 507)), ((39408428711605702737460858497514398568404784319164800999786441391502060828926994443568764296478538245689683270744918884394297324397062284714559700514663153 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS001G028082P07AtanPositive : QI := ⟨((59070964644553246915986084855990011616370855347252845656301649974236715571201543522683082622346499949236786291533005208009825846758078001465135450595150601320607285514719 : Rat) / (95462799072265625 * 2 ^ 507)), ((59070964644589909700751108888287683826329992927019494118386060684325328244562516925012868814918090461271351209824304528701958986067224199676308370415223747778821510131233 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS001G028082P07AtanValue : QI := ⟨((811898853477 : Rat) / 549755813888), ((405949426739 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_a6fa540c21f2547e : q11EdgeS001G028082P07AtanSeries.lo = N3.frac (39408428711221265577580225059651343543708907698126502342876280504460318629840009762412292585187748025058541985070411358690699382874269529251116088015688975) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G028082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ebe700a1ef1697a4 : q11EdgeS001G028082P07AtanSeries.hi = N3.frac (39408428711605702737460858497514398568404784319164800999786441391502060828926994443568764296478538245689683270744918884394297324397062284714559700514663153) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G028082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P07AtanSeries_exact : atser q11EdgeS001G028082P07AtanRatio = q11EdgeS001G028082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G028082P07AtanRatio q11EdgeS001G028082P07AtanDown q11EdgeS001G028082P07AtanUp q11EdgeS001G028082P07AtanH0 q11EdgeS001G028082P07AtanP6 q11EdgeS001G028082P07AtanSeries
    q11EdgeS001G028082P07AtanDown_exact q11EdgeS001G028082P07AtanUp_exact q11EdgeS001G028082P07AtanH0_exact q11EdgeS001G028082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P07AtanDown = N3.frac (51808114725) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G028082P07AtanUp = N3.frac (103616229451) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G028082P07AtanH0 = N3.frac (193601320946209912505278405626792922782873274804328758615898891383030918153271617805315460641633948177527196761592789873) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8e00874b2e32d76c
  have hBridge7 : q11EdgeS001G028082P07AtanP6 = N3.frac (373915497411854790106945549241251985049681392711347957223257297917166118952716797054409375500247753515167055697500705718994140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0c837a775019ee09
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (51808114725 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51808114725 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G028082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (51808114725 : Int) * (193601320946209912505278405626792922782873274804328758615898891383030918153271617805315460641633948177527196761592789873 : Int) * (((77 * 2 ^ 429 : Nat) : Int) : Int) = (10030119446492788701005675806777973277353164886199116252989321973772379725906781109344136099737993698636033676632247731473202179925 : Int) * 549755813888 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G028082P07AtanDown * q11EdgeS001G028082P07AtanH0) = N3.frac (10030119446492788701005675806777973277353164886199116252989321973772379725906781109344136099737993698636033676632247731473202179925) (((77 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (51808114725 : Int) * (373915497411854790106945549241251985049681392711347957223257297917166118952716797054409375500247753515167055697500705718994140625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (19371856987368813540901430034418919544087878418287293777216906528686045837585348672229382993032439880037296849116581457658112049102783203125 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G028082P07AtanDown * q11EdgeS001G028082P07AtanP6) = N3.frac (19371856987368813540901430034418919544087878418287293777216906528686045837585348672229382993032439880037296849116581457658112049102783203125) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (19371856987368813540901430034418919544087878418287293777216906528686045837585348672229382993032439880037296849116581457658112049102783203125 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (19371856987368813540901430034418919544087878418287293777216906528686045837585348672229382993032439880037296849116581457658112049102783203125 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G028082P07AtanDown * q11EdgeS001G028082P07AtanP6) / (13 : Rat)) = N3.frac (19371856987368813540901430034418919544087878418287293777216906528686045837585348672229382993032439880037296849116581457658112049102783203125) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((10030119446492788701005675806777973277353164886199116252989321973772379725906781109344136099737993698636033676632247731473202179925 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (19371856987368813540901430034418919544087878418287293777216906528686045837585348672229382993032439880037296849116581457658112049102783203125 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (39408428711221265577580225059651343543708907698126502342876280504460318629840009762412292585187748025058541985070411358690699382874269529251116088015688975 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G028082P07AtanDown * q11EdgeS001G028082P07AtanH0) - ((q11EdgeS001G028082P07AtanDown * q11EdgeS001G028082P07AtanP6) / (13 : Rat))) = N3.frac (39408428711221265577580225059651343543708907698126502342876280504460318629840009762412292585187748025058541985070411358690699382874269529251116088015688975) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((10030119446492788701005675806777973277353164886199116252989321973772379725906781109344136099737993698636033676632247731473202179925 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (19371856987368813540901430034418919544087878418287293777216906528686045837585348672229382993032439880037296849116581457658112049102783203125 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (39408428711224248843556279856936642363934208211736291876152696747702010033445427413471280728883271350039468980811937102405463336418748878506677916628970225 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G028082P07AtanDown * q11EdgeS001G028082P07AtanH0) + ((q11EdgeS001G028082P07AtanDown * q11EdgeS001G028082P07AtanP6) / (13 : Rat))) = N3.frac (39408428711224248843556279856936642363934208211736291876152696747702010033445427413471280728883271350039468980811937102405463336418748878506677916628970225) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((103616229451 : Int) * 549755813888 - (51808114725 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G028082P07AtanUp - q11EdgeS001G028082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((39408428711224248843556279856936642363934208211736291876152696747702010033445427413471280728883271350039468980811937102405463336418748878506677916628970225 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 507 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (39408428711605702737460858497514398568404784319164800999786441391502060828926994443568764296478538245689683270744918884394297324397062284714559700514663153 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G028082P07AtanDown * q11EdgeS001G028082P07AtanH0) + ((q11EdgeS001G028082P07AtanDown * q11EdgeS001G028082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G028082P07AtanUp - q11EdgeS001G028082P07AtanDown)) = N3.frac (39408428711605702737460858497514398568404784319164800999786441391502060828926994443568764296478538245689683270744918884394297324397062284714559700514663153) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G028082P07AtanSeries.lo = N3.frac (39408428711221265577580225059651343543708907698126502342876280504460318629840009762412292585187748025058541985070411358690699382874269529251116088015688975) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a6fa540c21f2547e
  have hBridge52 : q11EdgeS001G028082P07AtanSeries.hi = N3.frac (39408428711605702737460858497514398568404784319164800999786441391502060828926994443568764296478538245689683270744918884394297324397062284714559700514663153) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ebe700a1ef1697a4
  have hInt53 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (39408428711221265577580225059651343543708907698126502342876280504460318629840009762412292585187748025058541985070411358690699382874269529251116088015688975 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (39408428711221265577580225059651343543708907698126502342876280504460318629840009762412292585187748025058541985070411358690699382874269529251116088015688975 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G028082P07AtanDown * q11EdgeS001G028082P07AtanH0) - ((q11EdgeS001G028082P07AtanDown * q11EdgeS001G028082P07AtanP6) / (13 : Rat))) = q11EdgeS001G028082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (39408428711605702737460858497514398568404784319164800999786441391502060828926994443568764296478538245689683270744918884394297324397062284714559700514663153 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (39408428711605702737460858497514398568404784319164800999786441391502060828926994443568764296478538245689683270744918884394297324397062284714559700514663153 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G028082P07AtanDown * q11EdgeS001G028082P07AtanH0) + ((q11EdgeS001G028082P07AtanDown * q11EdgeS001G028082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G028082P07AtanUp - q11EdgeS001G028082P07AtanDown)) = q11EdgeS001G028082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e1c8791f2ff418c2 : q11EdgeS001G028082P07AtanShifted.lo = N3.frac (39408428711221265577580225059651343543708907698126502342876280504460318629840009762412292585187748025058541985070411358690699382874269529251116088015688975) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G028082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_db872754b9e2e4f2 : q11EdgeS001G028082P07AtanShifted.hi = N3.frac (39408428711605702737460858497514398568404784319164800999786441391502060828926994443568764296478538245689683270744918884394297324397062284714559700514663153) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G028082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P07AtanShifted_exact : atanS q11EdgeS001G028082P07AtanReduced = q11EdgeS001G028082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G028082P07AtanReduced q11EdgeS001G028082P07AtanRatio q11EdgeS001G028082P07AtanIndex q11EdgeS001G028082P07AtanSeries q11EdgeS001G028082P07AtanShifted
    q11EdgeS001G028082P07AtanIndex_exact q11EdgeS001G028082P07AtanRatio_exact q11EdgeS001G028082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P07AtanSeries.lo = N3.frac (39408428711221265577580225059651343543708907698126502342876280504460318629840009762412292585187748025058541985070411358690699382874269529251116088015688975) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a6fa540c21f2547e
  have hBridge5 : q11EdgeS001G028082P07AtanSeries.hi = N3.frac (39408428711605702737460858497514398568404784319164800999786441391502060828926994443568764296478538245689683270744918884394297324397062284714559700514663153) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ebe700a1ef1697a4
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (39408428711221265577580225059651343543708907698126502342876280504460318629840009762412292585187748025058541985070411358690699382874269529251116088015688975 : Int) * 1) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (39408428711221265577580225059651343543708907698126502342876280504460318629840009762412292585187748025058541985070411358690699382874269529251116088015688975 : Int) * 1 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G028082P07AtanSeries.lo) = N3.frac (39408428711221265577580225059651343543708907698126502342876280504460318629840009762412292585187748025058541985070411358690699382874269529251116088015688975) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (39408428711605702737460858497514398568404784319164800999786441391502060828926994443568764296478538245689683270744918884394297324397062284714559700514663153 : Int) * 1) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (39408428711605702737460858497514398568404784319164800999786441391502060828926994443568764296478538245689683270744918884394297324397062284714559700514663153 : Int) * 1 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G028082P07AtanSeries.hi) = N3.frac (39408428711605702737460858497514398568404784319164800999786441391502060828926994443568764296478538245689683270744918884394297324397062284714559700514663153) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G028082P07AtanShifted.lo = N3.frac (39408428711221265577580225059651343543708907698126502342876280504460318629840009762412292585187748025058541985070411358690699382874269529251116088015688975) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e1c8791f2ff418c2
  have hBridge17 : q11EdgeS001G028082P07AtanShifted.hi = N3.frac (39408428711605702737460858497514398568404784319164800999786441391502060828926994443568764296478538245689683270744918884394297324397062284714559700514663153) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_db872754b9e2e4f2
  have hInt18 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (39408428711221265577580225059651343543708907698126502342876280504460318629840009762412292585187748025058541985070411358690699382874269529251116088015688975 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (39408428711221265577580225059651343543708907698126502342876280504460318629840009762412292585187748025058541985070411358690699382874269529251116088015688975 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G028082P07AtanSeries.lo) = q11EdgeS001G028082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (39408428711605702737460858497514398568404784319164800999786441391502060828926994443568764296478538245689683270744918884394297324397062284714559700514663153 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (39408428711605702737460858497514398568404784319164800999786441391502060828926994443568764296478538245689683270744918884394297324397062284714559700514663153 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G028082P07AtanSeries.hi) = q11EdgeS001G028082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G028082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_fbaadd3f8569d5b2 : q11EdgeS001G028082P07AtanPositive.lo = N3.frac (59070964644553246915986084855990011616370855347252845656301649974236715571201543522683082622346499949236786291533005208009825846758078001465135450595150601320607285514719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G028082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_58fc34de87fe5092 : q11EdgeS001G028082P07AtanPositive.hi = N3.frac (59070964644589909700751108888287683826329992927019494118386060684325328244562516925012868814918090461271351209824304528701958986067224199676308370415223747778821510131233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G028082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P07AtanPositive_exact : atanP q11EdgeS001G028082P07AtanMagnitude = q11EdgeS001G028082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G028082P07AtanMagnitude q11EdgeS001G028082P07AtanReduced q11EdgeS001G028082P07AtanShifted q11EdgeS001G028082P07AtanPositive
    q11EdgeS001G028082P07AtanReduced_exact q11EdgeS001G028082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P07AtanMagnitude = N3.frac (18573743308284896449) (1750360068750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1750360068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1750360068749999999 rfl
  have hInt7 : (1 : Int) * 1750360068750000000 < (18573743308284896449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16823383239534896448 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G028082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G028082P07AtanShifted.lo = N3.frac (39408428711221265577580225059651343543708907698126502342876280504460318629840009762412292585187748025058541985070411358690699382874269529251116088015688975) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e1c8791f2ff418c2
  have hBridge24 : q11EdgeS001G028082P07AtanShifted.hi = N3.frac (39408428711605702737460858497514398568404784319164800999786441391502060828926994443568764296478538245689683270744918884394297324397062284714559700514663153) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_db872754b9e2e4f2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) - (39408428711605702737460858497514398568404784319164800999786441391502060828926994443568764296478538245689683270744918884394297324397062284714559700514663153 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (59070964644553246915986084855990011616370855347252845656301649974236715571201543522683082622346499949236786291533005208009825846758078001465135450595150601320607285514719 : Int) * 100000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G028082P07AtanShifted.hi) = N3.frac (59070964644553246915986084855990011616370855347252845656301649974236715571201543522683082622346499949236786291533005208009825846758078001465135450595150601320607285514719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) - (39408428711221265577580225059651343543708907698126502342876280504460318629840009762412292585187748025058541985070411358690699382874269529251116088015688975 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (59070964644589909700751108888287683826329992927019494118386060684325328244562516925012868814918090461271351209824304528701958986067224199676308370415223747778821510131233 : Int) * 200000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G028082P07AtanShifted.lo) = N3.frac (59070964644589909700751108888287683826329992927019494118386060684325328244562516925012868814918090461271351209824304528701958986067224199676308370415223747778821510131233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G028082P07AtanPositive.lo = N3.frac (59070964644553246915986084855990011616370855347252845656301649974236715571201543522683082622346499949236786291533005208009825846758078001465135450595150601320607285514719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fbaadd3f8569d5b2
  have hBridge46 : q11EdgeS001G028082P07AtanPositive.hi = N3.frac (59070964644589909700751108888287683826329992927019494118386060684325328244562516925012868814918090461271351209824304528701958986067224199676308370415223747778821510131233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_58fc34de87fe5092
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (59070964644553246915986084855990011616370855347252845656301649974236715571201543522683082622346499949236786291533005208009825846758078001465135450595150601320607285514719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (59070964644553246915986084855990011616370855347252845656301649974236715571201543522683082622346499949236786291533005208009825846758078001465135450595150601320607285514719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G028082P07AtanShifted.hi) = q11EdgeS001G028082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (59070964644589909700751108888287683826329992927019494118386060684325328244562516925012868814918090461271351209824304528701958986067224199676308370415223747778821510131233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (59070964644589909700751108888287683826329992927019494118386060684325328244562516925012868814918090461271351209824304528701958986067224199676308370415223747778821510131233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G028082P07AtanShifted.lo) = q11EdgeS001G028082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G028082P07AtanValue_exact : atanI q11EdgeS001G028082P07AtanArgument = q11EdgeS001G028082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G028082P07AtanArgument q11EdgeS001G028082P07AtanMagnitude q11EdgeS001G028082P07AtanPositive q11EdgeS001G028082P07AtanValue
    q11EdgeS001G028082P07AtanMagnitude_exact q11EdgeS001G028082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P07AtanArgument = N3.frac (18573743308284896449) (1750360068750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1750360068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1750360068749999999 rfl
  have hInt7 : (0 : Int) * 1750360068750000000 ≤ (18573743308284896449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18573743308284896449 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G028082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G028082P07AtanPositive.lo = N3.frac (59070964644553246915986084855990011616370855347252845656301649974236715571201543522683082622346499949236786291533005208009825846758078001465135450595150601320607285514719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fbaadd3f8569d5b2
  have hBridge10 : q11EdgeS001G028082P07AtanPositive.hi = N3.frac (59070964644589909700751108888287683826329992927019494118386060684325328244562516925012868814918090461271351209824304528701958986067224199676308370415223747778821510131233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_58fc34de87fe5092
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1623797706954 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (59070964644553246915986084855990011616370855347252845656301649974236715571201543522683082622346499949236786291533005208009825846758078001465135450595150601320607285514719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 35804689732016441317442443094217690727564771864828409246930962579778632314489702989386162457540589778869407299833712102488897701585267579513476984714931749133473697234944 rfl
  have hInt13 : (59070964644553246915986084855990011616370855347252845656301649974236715571201543522683082622346499949236786291533005208009825846758078001465135450595150601320607285514719 : Int) * 1099511627776 < ((1623797706954 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4193650093472303944803685891676190514730866417509333114797243712509330700660189948091295579791320149207223203238646675345898121198317362458957782337868250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS001G028082P07AtanPositive.lo) = N3.frac (1623797706954) 1099511627776 := root129_rdn_cert (1623797706954 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1623797706956 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (59070964644589909700751108888287683826329992927019494118386060684325328244562516925012868814918090461271351209824304528701958986067224199676308370415223747778821510131233 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 36117508062320403478569083056174408259629826364888104648461301976197527726803977416347587720650470737203729429011700284166410358730359099120400519319303023354471207927807 rfl
  have hInt17 : (59070964644589909700751108888287683826329992927019494118386060684325328244562516925012868814918090461271351209824304528701958986067224199676308370415223747778821510131233 : Int) * 1099511627776 ≤ (1623797706956 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3880831763168341783677045929719472982665811917449637713266904316090435288345915521129870316681439190872901074060658493668385464053225842852034247733496976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS001G028082P07AtanPositive.hi) = N3.frac (1623797706956) 1099511627776 := root129_rup_cert (1623797706956 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G028082P07AtanValue.lo = N3.frac (811898853477) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G028082P07AtanValue.hi = N3.frac (405949426739) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1623797706954 : Int) * 549755813888 = (811898853477 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G028082P07AtanPositive.lo) = q11EdgeS001G028082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1623797706956 : Int) * 274877906944 = (405949426739 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G028082P07AtanPositive.hi) = q11EdgeS001G028082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G028082P07 : EV := ⟨⟨((-430134839549 : Rat) / 549755813888), ((-860269679095 : Rat) / 1099511627776)⟩, ⟨((16963858861 : Rat) / 68719476736), ((542843483555 : Rat) / 2199023255552)⟩, ⟨((811898853477 : Rat) / 549755813888), ((405949426739 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G028082P07AtU_exact : edge q11EdgeS001G028082P07U q11EdgeS001G028082Y = q11EdgeS001G028082P07 := by
  refine q11Edge082_exact q11EdgeS001G028082P07U q11EdgeS001G028082Y q11EdgeS001G028082P07LogArgument q11EdgeS001G028082P07AtanArgument q11EdgeS001G028082P07LogValue q11EdgeS001G028082P07AtanValue q11EdgeS001G028082P07
    q11EdgeS001G028082P07LogArgument_exact q11EdgeS001G028082P07AtanArgument_exact q11EdgeS001G028082P07LogValue_exact q11EdgeS001G028082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P07U = N3.frac (798670962256250547307) (626728385934558855625) := rfl
  have hBridge5 : q11EdgeS001G028082Y = N3.frac (120424772730000000) (1002765417495294169) := rfl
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
  have hInt17 : 0 < (626728385934558855625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 626728385934558855624 rfl
  have hInt18 : (0 : Int) * 626728385934558855625 ≤ (798670962256250547307 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 798670962256250547307 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G028082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002765417495294169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002765417495294168 rfl
  have hInt22 : (0 : Int) * 1002765417495294169 ≤ (120424772730000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120424772730000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G028082P07LogValue.lo = N3.frac (16963858861) (34359738368) := rfl
  have hBridge25 : q11EdgeS001G028082P07LogValue.hi = N3.frac (542843483555) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (16963858861 : Int) * (68719476736 : Int) = (16963858861 : Int) * 2 * 34359738368 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P07LogValue.lo) = N3.frac (16963858861) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (542843483555 : Int) * (2199023255552 : Int) = (542843483555 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P07LogValue.hi) = N3.frac (542843483555) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G028082P07AtanValue.lo = N3.frac (811898853477) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G028082P07AtanValue.hi = N3.frac (405949426739) (274877906944) := rfl
  have hInt38 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((16963858861 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-51755617875 : Int) * 68719476736 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P07LogValue.lo) - (1 : Rat)) = N3.frac (-51755617875) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (626728385934558855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (344547573896165975180359761920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (798670962256250547307 : Int) * (-51755617875 : Int) * (344547573896165975180359761920 : Int) = (-330685673043144409253445618501 : Int) * 626728385934558855625 * 68719476736 := rfl
  have hBridge47 : (q11EdgeS001G028082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P07LogValue.lo) - (1 : Rat))) = N3.frac (-330685673043144409253445618501) (344547573896165975180359761920) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4306844673702074689754497024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (120424772730000000 : Int) * (811898853477 : Int) * (4306844673702074689754497024 : Int) = (763849491482150744392265625 : Int) * 1002765417495294169 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G028082Y * q11EdgeS001G028082P07AtanValue.lo) = N3.frac (763849491482150744392265625) (4306844673702074689754497024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (344547573896165975180359761920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4306844673702074689754497024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (344547573896165975180359761920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-330685673043144409253445618501 : Int) * 4306844673702074689754497024 + (763849491482150744392265625 : Int) * 344547573896165975180359761920) * (344547573896165975180359761920 : Int) = (-269577713724572349702064368501 : Int) * 344547573896165975180359761920 * 4306844673702074689754497024 := rfl
  have hBridge57 : ((q11EdgeS001G028082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082P07AtanValue.lo)) = N3.frac (-269577713724572349702064368501) (344547573896165975180359761920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((542843483555 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1656179771997 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1656179771997) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (626728385934558855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1378190295584663900721439047680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (798670962256250547307 : Int) * (-1656179771997 : Int) * (1378190295584663900721439047680000 : Int) = (-1322742692170181624127013722362079 : Int) * 626728385934558855625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G028082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P07LogValue.hi) - (1 : Rat))) = N3.frac (-1322742692170181624127013722362079) (1378190295584663900721439047680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2153422336851037344877248512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (120424772730000000 : Int) * (405949426739 : Int) * (2153422336851037344877248512 : Int) = (381924745741545781464609375 : Int) * 1002765417495294169 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G028082Y * q11EdgeS001G028082P07AtanValue.hi) = N3.frac (381924745741545781464609375) (2153422336851037344877248512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1378190295584663900721439047680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2153422336851037344877248512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1378190295584663900721439047680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1322742692170181624127013722362079 : Int) * 2153422336851037344877248512 + (381924745741545781464609375 : Int) * 1378190295584663900721439047680000) * (1378190295584663900721439047680000 : Int) = (-1078310854895592323989663722362079 : Int) * 1378190295584663900721439047680000 * 2153422336851037344877248512 := rfl
  have hBridge77 : ((q11EdgeS001G028082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082P07AtanValue.hi)) = N3.frac (-1078310854895592323989663722362079) (1378190295584663900721439047680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (344547573896165975180359761920 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-860269679098 : Int) * 344547573896165975180359761920 ≤ (-269577713724572349702064368501 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 212065090556422621046069264384 rfl
  have hInt80 : (-269577713724572349702064368501 : Int) * 1099511627776 < ((-860269679098 : Int)+1) * 344547573896165975180359761920 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132482483339743354134290497535 rfl
  have hBridge81 : (rdn ((q11EdgeS001G028082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082P07AtanValue.lo))) = N3.frac (-860269679098) 1099511627776 := root129_rdn_cert (-860269679098 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1378190295584663900721439047680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-860269679095 : Int)-1) * 1378190295584663900721439047680000 < (-1078310854895592323989663722362079 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057344895082038461812630351773695 rfl
  have hInt84 : (-1078310854895592323989663722362079 : Int) * 1099511627776 ≤ (-860269679095 : Int) * 1378190295584663900721439047680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 320845400502625438908808695906304 rfl
  have hBridge85 : (rup ((q11EdgeS001G028082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082P07AtanValue.hi))) = N3.frac (-860269679095) 1099511627776 := root129_rup_cert (-860269679095 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G028082P07.g.lo = N3.frac (-430134839549) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-860269679098 : Int) * 549755813888 = (-430134839549 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G028082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082P07AtanValue.lo))) = q11EdgeS001G028082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G028082P07.g.hi = N3.frac (-860269679095) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-860269679095 : Int) * 1099511627776 = (-860269679095 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G028082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082P07AtanValue.hi))) = q11EdgeS001G028082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G028082P07.l.lo = N3.frac (16963858861) (68719476736) := rfl
  have hInt97 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (16963858861 : Int) * 68719476736 = (16963858861 : Int) * 68719476736 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P07LogValue.lo) = q11EdgeS001G028082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G028082P07.l.hi = N3.frac (542843483555) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (542843483555 : Int) * 2199023255552 = (542843483555 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P07LogValue.hi) = q11EdgeS001G028082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G028082P07.a.lo = N3.frac (811898853477) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (811898853477 : Int) * 549755813888 = (811898853477 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G028082P07AtanValue.lo = q11EdgeS001G028082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G028082P07.a.hi = N3.frac (405949426739) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (405949426739 : Int) * 274877906944 = (405949426739 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G028082P07AtanValue.hi = q11EdgeS001G028082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G028082P07_exact : edge (q11EdgeS001G028082X - pinnedEdge 7) q11EdgeS001G028082Y = q11EdgeS001G028082P07 := by
  rw [q11EdgeS001G028082P07U_exact]
  exact q11EdgeS001G028082P07AtU_exact

end Li2Lean.P0.Q11Data
end
