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
def q11EdgeS004G014082F04U : Rat := ((37157682241365141499541 : Rat) / 5603632866192731045000)
def q11EdgeS004G014082F04LogArgument : Rat := ((1396520905118268910072449279017449050103210681 : Rat) / 31400701299075361992158195195706792025000000)
def q11EdgeS004G014082F04AtanArgument : Rat := ((37157682241365141499541 : Rat) / 3978386050650000000000)
theorem q11EdgeS004G014082F04U_exact : q11EdgeS004G014082X + frequencyEdge 4 = q11EdgeS004G014082F04U := by
  have hBridge1 : q11EdgeS004G014082X = N3.frac (11941334343497851797041) (5603632866192731045000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11941334343497851797041 : Int) * 2 + (9 : Int) * 5603632866192731045000) * (5603632866192731045000 : Int) = (37157682241365141499541 : Int) * 5603632866192731045000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G014082X + frequencyEdge 4) = N3.frac (37157682241365141499541) (5603632866192731045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G014082F04U = N3.frac (37157682241365141499541) (5603632866192731045000) := rfl
  have hInt9 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (37157682241365141499541 : Int) * 5603632866192731045000 = (37157682241365141499541 : Int) * 5603632866192731045000 := rfl
  have hBridge12 : (q11EdgeS004G014082X + frequencyEdge 4) = q11EdgeS004G014082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G014082F04LogArgument_exact : q11EdgeS004G014082F04U ^ 2 + q11EdgeS004G014082Y ^ 2 = q11EdgeS004G014082F04LogArgument := by
  have hBridge1 : q11EdgeS004G014082F04U = N3.frac (37157682241365141499541) (5603632866192731045000) := rfl
  have hInt2 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (37157682241365141499541 : Int) * (37157682241365141499541 : Int) * (31400701299075361992158195195706792025000000 : Int) = (1380693349550262405707026779017449050103210681 : Int) * 5603632866192731045000 * 5603632866192731045000 := rfl
  have hBridge6 : (q11EdgeS004G014082F04U * q11EdgeS004G014082F04U) = N3.frac (1380693349550262405707026779017449050103210681) (31400701299075361992158195195706792025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F04U ^ 2) = (q11EdgeS004G014082F04U * q11EdgeS004G014082F04U) := pow_two q11EdgeS004G014082F04U
  have hBridge8 : (q11EdgeS004G014082F04U ^ 2) = N3.frac (1380693349550262405707026779017449050103210681) (31400701299075361992158195195706792025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1380693349550262405707026779017449050103210681 : Int) * 1256028051963014479686327807828271681 + (633102222720260174616900000000000000 : Int) * 31400701299075361992158195195706792025000000) * (31400701299075361992158195195706792025000000 : Int) = (1396520905118268910072449279017449050103210681 : Int) * 31400701299075361992158195195706792025000000 * 1256028051963014479686327807828271681 := rfl
  have hBridge21 : ((q11EdgeS004G014082F04U ^ 2) + (q11EdgeS004G014082Y ^ 2)) = N3.frac (1396520905118268910072449279017449050103210681) (31400701299075361992158195195706792025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G014082F04LogArgument = N3.frac (1396520905118268910072449279017449050103210681) (31400701299075361992158195195706792025000000) := rfl
  have hInt23 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1396520905118268910072449279017449050103210681 : Int) * 31400701299075361992158195195706792025000000 = (1396520905118268910072449279017449050103210681 : Int) * 31400701299075361992158195195706792025000000 := rfl
  have hBridge26 : ((q11EdgeS004G014082F04U ^ 2) + (q11EdgeS004G014082Y ^ 2)) = q11EdgeS004G014082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G014082F04AtanArgument_exact : q11EdgeS004G014082F04U / q11EdgeS004G014082Y = q11EdgeS004G014082F04AtanArgument := by
  have hBridge1 : q11EdgeS004G014082F04U = N3.frac (37157682241365141499541) (5603632866192731045000) := rfl
  have hBridge2 : q11EdgeS004G014082Y = N3.frac (795677210130000000) (1120726573238546209) := rfl
  have hInt3 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3978386050650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (795677210130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (37157682241365141499541 : Int) * 1120726573238546209 * (3978386050650000000000 : Int) = (37157682241365141499541 : Int) * 5603632866192731045000 * (795677210130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G014082F04U / q11EdgeS004G014082Y) = N3.frac (37157682241365141499541) (3978386050650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G014082F04AtanArgument = N3.frac (37157682241365141499541) (3978386050650000000000) := rfl
  have hInt10 : (3978386050650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3978386050650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (37157682241365141499541 : Int) * 3978386050650000000000 = (37157682241365141499541 : Int) * 3978386050650000000000 := rfl
  have hBridge13 : (q11EdgeS004G014082F04U / q11EdgeS004G014082Y) = q11EdgeS004G014082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G014082F04LogK : Int := 6
def q11EdgeS004G014082F04LogDown : Rat := ((764060848009 : Rat) / 1099511627776)
def q11EdgeS004G014082F04LogUp : Rat := ((382030424005 : Rat) / 549755813888)
def q11EdgeS004G014082F04LogY : Rat := ((-335450779767 : Rat) / 1863572475785)
theorem q11EdgeS004G014082F04LogK_exact : logRed q11EdgeS004G014082F04LogArgument = q11EdgeS004G014082F04LogK := by
  have hBridge1 : q11EdgeS004G014082F04LogArgument = N3.frac (1396520905118268910072449279017449050103210681) (31400701299075361992158195195706792025000000) := rfl
  have hInt2 : (31400701299075361992158195195706792025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5582078352595438124311874611786508377379721 : Int) * 1396520905118268910072449279017449050103210681 + (-248258439808706624655884180112394392070725440 : Int) * 31400701299075361992158195195706792025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G014082F04LogArgument.num = (1396520905118268910072449279017449050103210681 : Int) ∧ q11EdgeS004G014082F04LogArgument.den = (31400701299075361992158195195706792025000000 : Nat) := N3.canonical hInt2 (5582078352595438124311874611786508377379721) (-248258439808706624655884180112394392070725440) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1396520905118268910072449279017449050103210681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1396520905118268910072449279017449050103210681 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1396520905118268910072449279017449050103210681 = 149 := N3.log2 hInt5 hInt6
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
  have hInt21 : (1396520905118268910072449279017449050103210681 : Int) * 1 * (1004822441570411583749062246262617344800000000 : Int) = (1396520905118268910072449279017449050103210681 : Int) * 31400701299075361992158195195706792025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G014082F04LogArgument / pow2z (5 : Int)) = N3.frac (1396520905118268910072449279017449050103210681) (1004822441570411583749062246262617344800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1004822441570411583749062246262617344800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1004822441570411583749062246262617344799999999 rfl
  have hInt41 : (4 : Int) * 1004822441570411583749062246262617344800000000 < (1396520905118268910072449279017449050103210681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 170272949073160395221098852001877771109632042 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G014082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G014082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G014082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1396520905118268910072449279017449050103210681 : Int) - (Nat.log2 31400701299075361992158195195706792025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G014082F04LogArgument (5) he hBridge42
theorem q11EdgeS004G014082F04LogDown_exact : rdn (q11EdgeS004G014082F04LogArgument / pow2z q11EdgeS004G014082F04LogK) = q11EdgeS004G014082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G014082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS004G014082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G014082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082F04LogArgument = N3.frac (1396520905118268910072449279017449050103210681) (31400701299075361992158195195706792025000000) := rfl
  have hInt10 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2009644883140823167498124492525234689600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1396520905118268910072449279017449050103210681 : Int) * 1 * (2009644883140823167498124492525234689600000000 : Int) = (1396520905118268910072449279017449050103210681 : Int) * 31400701299075361992158195195706792025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082F04LogArgument / pow2z q11EdgeS004G014082F04LogK) = N3.frac (1396520905118268910072449279017449050103210681) (2009644883140823167498124492525234689600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2009644883140823167498124492525234689600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (764060848009 : Int) * 2009644883140823167498124492525234689600000000 ≤ (1396520905118268910072449279017449050103210681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 275642384121622187789408218606263663779475456 rfl
  have hInt18 : (1396520905118268910072449279017449050103210681 : Int) * 1099511627776 < ((764060848009 : Int)+1) * 2009644883140823167498124492525234689600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1734002499019200979708716273918971025820524543 rfl
  have hBridge19 : (rdn (q11EdgeS004G014082F04LogArgument / pow2z q11EdgeS004G014082F04LogK)) = N3.frac (764060848009) 1099511627776 := root129_rdn_cert (764060848009 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G014082F04LogDown = N3.frac (764060848009) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (764060848009 : Int) * 1099511627776 = (764060848009 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G014082F04LogArgument / pow2z q11EdgeS004G014082F04LogK)) = q11EdgeS004G014082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G014082F04LogUp_exact : rup (q11EdgeS004G014082F04LogArgument / pow2z q11EdgeS004G014082F04LogK) = q11EdgeS004G014082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G014082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS004G014082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G014082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082F04LogArgument = N3.frac (1396520905118268910072449279017449050103210681) (31400701299075361992158195195706792025000000) := rfl
  have hInt10 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2009644883140823167498124492525234689600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1396520905118268910072449279017449050103210681 : Int) * 1 * (2009644883140823167498124492525234689600000000 : Int) = (1396520905118268910072449279017449050103210681 : Int) * 31400701299075361992158195195706792025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082F04LogArgument / pow2z q11EdgeS004G014082F04LogK) = N3.frac (1396520905118268910072449279017449050103210681) (2009644883140823167498124492525234689600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2009644883140823167498124492525234689600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((764060848010 : Int)-1) * 2009644883140823167498124492525234689600000000 < (1396520905118268910072449279017449050103210681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 275642384121622187789408218606263663779475455 rfl
  have hInt18 : (1396520905118268910072449279017449050103210681 : Int) * 1099511627776 ≤ (764060848010 : Int) * 2009644883140823167498124492525234689600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1734002499019200979708716273918971025820524544 rfl
  have hBridge19 : (rup (q11EdgeS004G014082F04LogArgument / pow2z q11EdgeS004G014082F04LogK)) = N3.frac (764060848010) 1099511627776 := root129_rup_cert (764060848010 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G014082F04LogUp = N3.frac (382030424005) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (764060848010 : Int) * 549755813888 = (382030424005 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G014082F04LogArgument / pow2z q11EdgeS004G014082F04LogK)) = q11EdgeS004G014082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G014082F04LogY_exact : logCoordinate q11EdgeS004G014082F04LogDown = q11EdgeS004G014082F04LogY := by
  have hBridge1 : q11EdgeS004G014082F04LogDown = N3.frac (764060848009) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((764060848009 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-335450779767 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G014082F04LogDown - (1 : Rat)) = N3.frac (-335450779767) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((764060848009 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1863572475785 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G014082F04LogDown + (1 : Rat)) = N3.frac (1863572475785) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1863572475785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1863572475785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-335450779767 : Int) * 1099511627776 * (1863572475785 : Int) = (-335450779767 : Int) * 1099511627776 * (1863572475785 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G014082F04LogDown - (1 : Rat)) / (q11EdgeS004G014082F04LogDown + (1 : Rat))) = N3.frac (-335450779767) (1863572475785) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G014082F04LogDown = ((q11EdgeS004G014082F04LogDown - (1 : Rat)) / (q11EdgeS004G014082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G014082F04LogDown = N3.frac (-335450779767) (1863572475785) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G014082F04LogY = N3.frac (-335450779767) (1863572475785) := rfl
  have hInt23 : (1863572475785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1863572475785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-335450779767 : Int) * 1863572475785 = (-335450779767 : Int) * 1863572475785 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G014082F04LogDown = q11EdgeS004G014082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G014082F04LogH0 : Rat := ((39328863284396417570219345969371341748146277482004912307226920205924480526797331816233250491945108847656695166971725504575068 : Rat) / 38900358152778749384338797592074345396995306261554197151308405984913428627730266150670710359010896028051284993683741923828125)
def q11EdgeS004G014082F04LogH1 : Rat := ((11424038826779754919949952132883420994242936005521559939203560757195017598927329288511219450548802861 : Rat) / 33603327114033592231200267948320431841528808058265578125619808012949257324301051365265056616652734375)
def q11EdgeS004G014082F04LogH2 : Rat := ((660372893428482494234707178290781168411821754069918493708052794572281885408 : Rat) / 3225287623025493051324818302173107199998470384135930456310779058474243328125)
def q11EdgeS004G014082F04LogH3 : Rat := ((136103673892443957168111335089868551153204305373847 : Rat) / 928700918448378730040064088634767424071272447798125)
def q11EdgeS004G014082F04LogH4 : Rat := ((39214671128354373554197076 : Rat) / 343817334877840006725256275)
def q11EdgeS004G014082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G014082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G014082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G014082F04LogP1 : Rat := ((112527225646288336574289 : Rat) / 3472902372503434411366225)
def q11EdgeS004G014082F04LogP2 : Rat := ((12662376511650691546830109028011460716015855521 : Rat) / 12061050888939983507013819332919057455471070750625)
def q11EdgeS004G014082F04LogP3 : Rat := ((1424862098944778741887823312919038178719398096449988802423532707299569 : Rat) / 41886852247084325341880757171079314285694420573193902030010117642522640625)
def q11EdgeS004G014082F04LogP4 : Rat := ((160335778922803135838399057616838882388816571261791514512608593998263083263246677469546181441 : Rat) / 145468948545599966368832328780607930049908259992491680197488346376403711360610611970844400937890625)
def q11EdgeS004G014082F04LogP5 : Rat := ((18042140374019669950554479654616574635968183076988899434850810780412845891925604917219706770390594660966179169570449 : Rat) / 505199456529594147848555812884082407753185795604599963004005272531343228931561898060658576091050597766899805112775869140625)
def q11EdgeS004G014082F04LogP6 : Rat := ((2030232001009320445516775683721400752352867135815303030093877623441890877635955064570636210357171540647199635751727373005178388096307585761 : Rat) / 1754508391169073195281081184198253184585271730908082389790900795735446150571413429868473566264423057600445663349419167292986153445749965722900390625)
theorem q11EdgeS004G014082F04LogH6_exact : hsum (q11EdgeS004G014082F04LogY ^ 2) 6 0 = q11EdgeS004G014082F04LogH6 := by
  have hBridge1 : q11EdgeS004G014082F04LogY = N3.frac (-335450779767) (1863572475785) := rfl
  have hInt2 : (1863572475785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1863572475785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3472902372503434411366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-335450779767 : Int) * (-335450779767 : Int) * (3472902372503434411366225 : Int) = (112527225646288336574289 : Int) * 1863572475785 * 1863572475785 := rfl
  have hBridge6 : (q11EdgeS004G014082F04LogY * q11EdgeS004G014082F04LogY) = N3.frac (112527225646288336574289) (3472902372503434411366225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F04LogY ^ 2) = (q11EdgeS004G014082F04LogY * q11EdgeS004G014082F04LogY) := pow_two q11EdgeS004G014082F04LogY
  have hBridge8 : (q11EdgeS004G014082F04LogY ^ 2) = N3.frac (112527225646288336574289) (3472902372503434411366225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G014082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G014082F04LogH5_exact : hsum (q11EdgeS004G014082F04LogY ^ 2) 5 1 = q11EdgeS004G014082F04LogH5 := by
  have hBridge1 : q11EdgeS004G014082F04LogY = N3.frac (-335450779767) (1863572475785) := rfl
  have hInt2 : (1863572475785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1863572475785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3472902372503434411366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-335450779767 : Int) * (-335450779767 : Int) * (3472902372503434411366225 : Int) = (112527225646288336574289 : Int) * 1863572475785 * 1863572475785 := rfl
  have hBridge6 : (q11EdgeS004G014082F04LogY * q11EdgeS004G014082F04LogY) = N3.frac (112527225646288336574289) (3472902372503434411366225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F04LogY ^ 2) = (q11EdgeS004G014082F04LogY * q11EdgeS004G014082F04LogY) := pow_two q11EdgeS004G014082F04LogY
  have hBridge8 : (q11EdgeS004G014082F04LogY ^ 2) = N3.frac (112527225646288336574289) (3472902372503434411366225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3472902372503434411366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (112527225646288336574289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3472902372503434411366225 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G014082F04LogY ^ 2) * q11EdgeS004G014082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G014082F04LogY ^ 2) * q11EdgeS004G014082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G014082F04LogY ^ 2) * q11EdgeS004G014082F04LogH6)) = q11EdgeS004G014082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082F04LogY ^ 2) 5 0 q11EdgeS004G014082F04LogH6 q11EdgeS004G014082F04LogH5 q11EdgeS004G014082F04LogH6_exact hBridge32
theorem q11EdgeS004G014082F04LogH4_exact : hsum (q11EdgeS004G014082F04LogY ^ 2) 4 2 = q11EdgeS004G014082F04LogH4 := by
  have hBridge1 : q11EdgeS004G014082F04LogY = N3.frac (-335450779767) (1863572475785) := rfl
  have hInt2 : (1863572475785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1863572475785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3472902372503434411366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-335450779767 : Int) * (-335450779767 : Int) * (3472902372503434411366225 : Int) = (112527225646288336574289 : Int) * 1863572475785 * 1863572475785 := rfl
  have hBridge6 : (q11EdgeS004G014082F04LogY * q11EdgeS004G014082F04LogY) = N3.frac (112527225646288336574289) (3472902372503434411366225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F04LogY ^ 2) = (q11EdgeS004G014082F04LogY * q11EdgeS004G014082F04LogY) := pow_two q11EdgeS004G014082F04LogY
  have hBridge8 : (q11EdgeS004G014082F04LogY ^ 2) = N3.frac (112527225646288336574289) (3472902372503434411366225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082F04LogH4 = N3.frac (39214671128354373554197076) (343817334877840006725256275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3472902372503434411366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38201926097537778525028475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (112527225646288336574289 : Int) * (1 : Int) * (38201926097537778525028475 : Int) = (112527225646288336574289 : Int) * 3472902372503434411366225 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G014082F04LogY ^ 2) * q11EdgeS004G014082F04LogH5) = N3.frac (112527225646288336574289) (38201926097537778525028475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38201926097537778525028475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (343817334877840006725256275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38201926097537778525028475 + (112527225646288336574289 : Int) * 9) * (343817334877840006725256275 : Int) = (39214671128354373554197076 : Int) * 9 * 38201926097537778525028475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G014082F04LogY ^ 2) * q11EdgeS004G014082F04LogH5)) = N3.frac (39214671128354373554197076) (343817334877840006725256275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (343817334877840006725256275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (343817334877840006725256275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39214671128354373554197076 : Int) * 343817334877840006725256275 = (39214671128354373554197076 : Int) * 343817334877840006725256275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G014082F04LogY ^ 2) * q11EdgeS004G014082F04LogH5)) = q11EdgeS004G014082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082F04LogY ^ 2) 4 1 q11EdgeS004G014082F04LogH5 q11EdgeS004G014082F04LogH4 q11EdgeS004G014082F04LogH5_exact hBridge32
theorem q11EdgeS004G014082F04LogH3_exact : hsum (q11EdgeS004G014082F04LogY ^ 2) 3 3 = q11EdgeS004G014082F04LogH3 := by
  have hBridge1 : q11EdgeS004G014082F04LogY = N3.frac (-335450779767) (1863572475785) := rfl
  have hInt2 : (1863572475785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1863572475785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3472902372503434411366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-335450779767 : Int) * (-335450779767 : Int) * (3472902372503434411366225 : Int) = (112527225646288336574289 : Int) * 1863572475785 * 1863572475785 := rfl
  have hBridge6 : (q11EdgeS004G014082F04LogY * q11EdgeS004G014082F04LogY) = N3.frac (112527225646288336574289) (3472902372503434411366225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F04LogY ^ 2) = (q11EdgeS004G014082F04LogY * q11EdgeS004G014082F04LogY) := pow_two q11EdgeS004G014082F04LogY
  have hBridge8 : (q11EdgeS004G014082F04LogY ^ 2) = N3.frac (112527225646288336574289) (3472902372503434411366225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082F04LogH3 = N3.frac (136103673892443957168111335089868551153204305373847) (928700918448378730040064088634767424071272447798125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082F04LogH4 = N3.frac (39214671128354373554197076) (343817334877840006725256275) := rfl
  have hInt19 : (3472902372503434411366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (343817334877840006725256275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (132671559778339818577152012662109632010181778256875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (112527225646288336574289 : Int) * (39214671128354373554197076 : Int) * (132671559778339818577152012662109632010181778256875 : Int) = (490302016300591227279903203965559877574646730996 : Int) * 3472902372503434411366225 * 343817334877840006725256275 := rfl
  have hBridge23 : ((q11EdgeS004G014082F04LogY ^ 2) * q11EdgeS004G014082F04LogH4) = N3.frac (490302016300591227279903203965559877574646730996) (132671559778339818577152012662109632010181778256875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (132671559778339818577152012662109632010181778256875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (928700918448378730040064088634767424071272447798125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 132671559778339818577152012662109632010181778256875 + (490302016300591227279903203965559877574646730996 : Int) * 7) * (928700918448378730040064088634767424071272447798125 : Int) = (136103673892443957168111335089868551153204305373847 : Int) * 7 * 132671559778339818577152012662109632010181778256875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G014082F04LogY ^ 2) * q11EdgeS004G014082F04LogH4)) = N3.frac (136103673892443957168111335089868551153204305373847) (928700918448378730040064088634767424071272447798125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (928700918448378730040064088634767424071272447798125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (928700918448378730040064088634767424071272447798125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (136103673892443957168111335089868551153204305373847 : Int) * 928700918448378730040064088634767424071272447798125 = (136103673892443957168111335089868551153204305373847 : Int) * 928700918448378730040064088634767424071272447798125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G014082F04LogY ^ 2) * q11EdgeS004G014082F04LogH4)) = q11EdgeS004G014082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082F04LogY ^ 2) 3 2 q11EdgeS004G014082F04LogH4 q11EdgeS004G014082F04LogH3 q11EdgeS004G014082F04LogH4_exact hBridge32
theorem q11EdgeS004G014082F04LogH2_exact : hsum (q11EdgeS004G014082F04LogY ^ 2) 2 4 = q11EdgeS004G014082F04LogH2 := by
  have hBridge1 : q11EdgeS004G014082F04LogY = N3.frac (-335450779767) (1863572475785) := rfl
  have hInt2 : (1863572475785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1863572475785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3472902372503434411366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-335450779767 : Int) * (-335450779767 : Int) * (3472902372503434411366225 : Int) = (112527225646288336574289 : Int) * 1863572475785 * 1863572475785 := rfl
  have hBridge6 : (q11EdgeS004G014082F04LogY * q11EdgeS004G014082F04LogY) = N3.frac (112527225646288336574289) (3472902372503434411366225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F04LogY ^ 2) = (q11EdgeS004G014082F04LogY * q11EdgeS004G014082F04LogY) := pow_two q11EdgeS004G014082F04LogY
  have hBridge8 : (q11EdgeS004G014082F04LogY ^ 2) = N3.frac (112527225646288336574289) (3472902372503434411366225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082F04LogH2 = N3.frac (660372893428482494234707178290781168411821754069918493708052794572281885408) (3225287623025493051324818302173107199998470384135930456310779058474243328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082F04LogH3 = N3.frac (136103673892443957168111335089868551153204305373847) (928700918448378730040064088634767424071272447798125) := rfl
  have hInt19 : (3472902372503434411366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (928700918448378730040064088634767424071272447798125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3225287623025493051324818302173107199998470384135930456310779058474243328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (112527225646288336574289 : Int) * (136103673892443957168111335089868551153204305373847 : Int) * (3225287623025493051324818302173107199998470384135930456310779058474243328125 : Int) = (15315368823383883969743517856159728412127677242732402445896982877433219783 : Int) * 3472902372503434411366225 * 928700918448378730040064088634767424071272447798125 := rfl
  have hBridge23 : ((q11EdgeS004G014082F04LogY ^ 2) * q11EdgeS004G014082F04LogH3) = N3.frac (15315368823383883969743517856159728412127677242732402445896982877433219783) (3225287623025493051324818302173107199998470384135930456310779058474243328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3225287623025493051324818302173107199998470384135930456310779058474243328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3225287623025493051324818302173107199998470384135930456310779058474243328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3225287623025493051324818302173107199998470384135930456310779058474243328125 + (15315368823383883969743517856159728412127677242732402445896982877433219783 : Int) * 5) * (3225287623025493051324818302173107199998470384135930456310779058474243328125 : Int) = (660372893428482494234707178290781168411821754069918493708052794572281885408 : Int) * 5 * 3225287623025493051324818302173107199998470384135930456310779058474243328125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G014082F04LogY ^ 2) * q11EdgeS004G014082F04LogH3)) = N3.frac (660372893428482494234707178290781168411821754069918493708052794572281885408) (3225287623025493051324818302173107199998470384135930456310779058474243328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3225287623025493051324818302173107199998470384135930456310779058474243328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3225287623025493051324818302173107199998470384135930456310779058474243328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (660372893428482494234707178290781168411821754069918493708052794572281885408 : Int) * 3225287623025493051324818302173107199998470384135930456310779058474243328125 = (660372893428482494234707178290781168411821754069918493708052794572281885408 : Int) * 3225287623025493051324818302173107199998470384135930456310779058474243328125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G014082F04LogY ^ 2) * q11EdgeS004G014082F04LogH3)) = q11EdgeS004G014082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082F04LogY ^ 2) 2 3 q11EdgeS004G014082F04LogH3 q11EdgeS004G014082F04LogH2 q11EdgeS004G014082F04LogH3_exact hBridge32
theorem q11EdgeS004G014082F04LogH1_exact : hsum (q11EdgeS004G014082F04LogY ^ 2) 1 5 = q11EdgeS004G014082F04LogH1 := by
  have hBridge1 : q11EdgeS004G014082F04LogY = N3.frac (-335450779767) (1863572475785) := rfl
  have hInt2 : (1863572475785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1863572475785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3472902372503434411366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-335450779767 : Int) * (-335450779767 : Int) * (3472902372503434411366225 : Int) = (112527225646288336574289 : Int) * 1863572475785 * 1863572475785 := rfl
  have hBridge6 : (q11EdgeS004G014082F04LogY * q11EdgeS004G014082F04LogY) = N3.frac (112527225646288336574289) (3472902372503434411366225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F04LogY ^ 2) = (q11EdgeS004G014082F04LogY * q11EdgeS004G014082F04LogY) := pow_two q11EdgeS004G014082F04LogY
  have hBridge8 : (q11EdgeS004G014082F04LogY ^ 2) = N3.frac (112527225646288336574289) (3472902372503434411366225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082F04LogH1 = N3.frac (11424038826779754919949952132883420994242936005521559939203560757195017598927329288511219450548802861) (33603327114033592231200267948320431841528808058265578125619808012949257324301051365265056616652734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082F04LogH2 = N3.frac (660372893428482494234707178290781168411821754069918493708052794572281885408) (3225287623025493051324818302173107199998470384135930456310779058474243328125) := rfl
  have hInt19 : (3472902372503434411366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3225287623025493051324818302173107199998470384135930456310779058474243328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11201109038011197410400089316106810613842936019421859375206602670983085774767017121755018872217578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (112527225646288336574289 : Int) * (660372893428482494234707178290781168411821754069918493708052794572281885408 : Int) * (11201109038011197410400089316106810613842936019421859375206602670983085774767017121755018872217578125 : Int) = (74309929589519169849954272258870126799999995366566854665652695403977274720104055585400192777074912 : Int) * 3472902372503434411366225 * 3225287623025493051324818302173107199998470384135930456310779058474243328125 := rfl
  have hBridge23 : ((q11EdgeS004G014082F04LogY ^ 2) * q11EdgeS004G014082F04LogH2) = N3.frac (74309929589519169849954272258870126799999995366566854665652695403977274720104055585400192777074912) (11201109038011197410400089316106810613842936019421859375206602670983085774767017121755018872217578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11201109038011197410400089316106810613842936019421859375206602670983085774767017121755018872217578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33603327114033592231200267948320431841528808058265578125619808012949257324301051365265056616652734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11201109038011197410400089316106810613842936019421859375206602670983085774767017121755018872217578125 + (74309929589519169849954272258870126799999995366566854665652695403977274720104055585400192777074912 : Int) * 3) * (33603327114033592231200267948320431841528808058265578125619808012949257324301051365265056616652734375 : Int) = (11424038826779754919949952132883420994242936005521559939203560757195017598927329288511219450548802861 : Int) * 3 * 11201109038011197410400089316106810613842936019421859375206602670983085774767017121755018872217578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G014082F04LogY ^ 2) * q11EdgeS004G014082F04LogH2)) = N3.frac (11424038826779754919949952132883420994242936005521559939203560757195017598927329288511219450548802861) (33603327114033592231200267948320431841528808058265578125619808012949257324301051365265056616652734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33603327114033592231200267948320431841528808058265578125619808012949257324301051365265056616652734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33603327114033592231200267948320431841528808058265578125619808012949257324301051365265056616652734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11424038826779754919949952132883420994242936005521559939203560757195017598927329288511219450548802861 : Int) * 33603327114033592231200267948320431841528808058265578125619808012949257324301051365265056616652734375 = (11424038826779754919949952132883420994242936005521559939203560757195017598927329288511219450548802861 : Int) * 33603327114033592231200267948320431841528808058265578125619808012949257324301051365265056616652734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G014082F04LogY ^ 2) * q11EdgeS004G014082F04LogH2)) = q11EdgeS004G014082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082F04LogY ^ 2) 1 4 q11EdgeS004G014082F04LogH2 q11EdgeS004G014082F04LogH1 q11EdgeS004G014082F04LogH2_exact hBridge32
theorem q11EdgeS004G014082F04LogH0_exact : hsum (q11EdgeS004G014082F04LogY ^ 2) 0 6 = q11EdgeS004G014082F04LogH0 := by
  have hBridge1 : q11EdgeS004G014082F04LogY = N3.frac (-335450779767) (1863572475785) := rfl
  have hInt2 : (1863572475785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1863572475785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3472902372503434411366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-335450779767 : Int) * (-335450779767 : Int) * (3472902372503434411366225 : Int) = (112527225646288336574289 : Int) * 1863572475785 * 1863572475785 := rfl
  have hBridge6 : (q11EdgeS004G014082F04LogY * q11EdgeS004G014082F04LogY) = N3.frac (112527225646288336574289) (3472902372503434411366225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F04LogY ^ 2) = (q11EdgeS004G014082F04LogY * q11EdgeS004G014082F04LogY) := pow_two q11EdgeS004G014082F04LogY
  have hBridge8 : (q11EdgeS004G014082F04LogY ^ 2) = N3.frac (112527225646288336574289) (3472902372503434411366225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082F04LogH0 = N3.frac (39328863284396417570219345969371341748146277482004912307226920205924480526797331816233250491945108847656695166971725504575068) (38900358152778749384338797592074345396995306261554197151308405984913428627730266150670710359010896028051284993683741923828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082F04LogH1 = N3.frac (11424038826779754919949952132883420994242936005521559939203560757195017598927329288511219450548802861) (33603327114033592231200267948320431841528808058265578125619808012949257324301051365265056616652734375) := rfl
  have hInt19 : (3472902372503434411366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33603327114033592231200267948320431841528808058265578125619808012949257324301051365265056616652734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38900358152778749384338797592074345396995306261554197151308405984913428627730266150670710359010896028051284993683741923828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (112527225646288336574289 : Int) * (11424038826779754919949952132883420994242936005521559939203560757195017598927329288511219450548802861 : Int) * (38900358152778749384338797592074345396995306261554197151308405984913428627730266150670710359010896028051284993683741923828125 : Int) = (428505131617668185880548377296996351150971220450715155918514221011051899067065665562540132934212819605410173287983580746943 : Int) * 3472902372503434411366225 * 33603327114033592231200267948320431841528808058265578125619808012949257324301051365265056616652734375 := rfl
  have hBridge23 : ((q11EdgeS004G014082F04LogY ^ 2) * q11EdgeS004G014082F04LogH1) = N3.frac (428505131617668185880548377296996351150971220450715155918514221011051899067065665562540132934212819605410173287983580746943) (38900358152778749384338797592074345396995306261554197151308405984913428627730266150670710359010896028051284993683741923828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38900358152778749384338797592074345396995306261554197151308405984913428627730266150670710359010896028051284993683741923828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (38900358152778749384338797592074345396995306261554197151308405984913428627730266150670710359010896028051284993683741923828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38900358152778749384338797592074345396995306261554197151308405984913428627730266150670710359010896028051284993683741923828125 + (428505131617668185880548377296996351150971220450715155918514221011051899067065665562540132934212819605410173287983580746943 : Int) * 1) * (38900358152778749384338797592074345396995306261554197151308405984913428627730266150670710359010896028051284993683741923828125 : Int) = (39328863284396417570219345969371341748146277482004912307226920205924480526797331816233250491945108847656695166971725504575068 : Int) * 1 * 38900358152778749384338797592074345396995306261554197151308405984913428627730266150670710359010896028051284993683741923828125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G014082F04LogY ^ 2) * q11EdgeS004G014082F04LogH1)) = N3.frac (39328863284396417570219345969371341748146277482004912307226920205924480526797331816233250491945108847656695166971725504575068) (38900358152778749384338797592074345396995306261554197151308405984913428627730266150670710359010896028051284993683741923828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38900358152778749384338797592074345396995306261554197151308405984913428627730266150670710359010896028051284993683741923828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38900358152778749384338797592074345396995306261554197151308405984913428627730266150670710359010896028051284993683741923828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39328863284396417570219345969371341748146277482004912307226920205924480526797331816233250491945108847656695166971725504575068 : Int) * 38900358152778749384338797592074345396995306261554197151308405984913428627730266150670710359010896028051284993683741923828125 = (39328863284396417570219345969371341748146277482004912307226920205924480526797331816233250491945108847656695166971725504575068 : Int) * 38900358152778749384338797592074345396995306261554197151308405984913428627730266150670710359010896028051284993683741923828125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G014082F04LogY ^ 2) * q11EdgeS004G014082F04LogH1)) = q11EdgeS004G014082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082F04LogY ^ 2) 0 5 q11EdgeS004G014082F04LogH1 q11EdgeS004G014082F04LogH0 q11EdgeS004G014082F04LogH1_exact hBridge32
theorem q11EdgeS004G014082F04LogP0_exact : (q11EdgeS004G014082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G014082F04LogP0 := by
  have hBridge1 : q11EdgeS004G014082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G014082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G014082F04LogP1_exact : (q11EdgeS004G014082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G014082F04LogP1 := by
  have hBridge1 : q11EdgeS004G014082F04LogP1 = N3.frac (112527225646288336574289) (3472902372503434411366225) := rfl
  have hBridge2 : q11EdgeS004G014082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G014082F04LogY = N3.frac (-335450779767) (1863572475785) := rfl
  have hInt4 : (1863572475785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1863572475785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3472902372503434411366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-335450779767 : Int) * (-335450779767 : Int) * (3472902372503434411366225 : Int) = (112527225646288336574289 : Int) * 1863572475785 * 1863572475785 := rfl
  have hBridge8 : (q11EdgeS004G014082F04LogY * q11EdgeS004G014082F04LogY) = N3.frac (112527225646288336574289) (3472902372503434411366225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082F04LogY ^ 2) = (q11EdgeS004G014082F04LogY * q11EdgeS004G014082F04LogY) := pow_two q11EdgeS004G014082F04LogY
  have hBridge10 : (q11EdgeS004G014082F04LogY ^ 2) = N3.frac (112527225646288336574289) (3472902372503434411366225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3472902372503434411366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3472902372503434411366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (112527225646288336574289 : Int) * (3472902372503434411366225 : Int) = (112527225646288336574289 : Int) * 1 * 3472902372503434411366225 := rfl
  have hBridge15 : (q11EdgeS004G014082F04LogP0 * (q11EdgeS004G014082F04LogY ^ 2)) = N3.frac (112527225646288336574289) (3472902372503434411366225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3472902372503434411366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3472902372503434411366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (112527225646288336574289 : Int) * 3472902372503434411366225 = (112527225646288336574289 : Int) * 3472902372503434411366225 := rfl
  have hBridge19 : (q11EdgeS004G014082F04LogP0 * (q11EdgeS004G014082F04LogY ^ 2)) = q11EdgeS004G014082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082F04LogY ^ 2) 0 q11EdgeS004G014082F04LogP0 q11EdgeS004G014082F04LogP1 q11EdgeS004G014082F04LogP0_exact hBridge19
theorem q11EdgeS004G014082F04LogP2_exact : (q11EdgeS004G014082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G014082F04LogP2 := by
  have hBridge1 : q11EdgeS004G014082F04LogP2 = N3.frac (12662376511650691546830109028011460716015855521) (12061050888939983507013819332919057455471070750625) := rfl
  have hBridge2 : q11EdgeS004G014082F04LogP1 = N3.frac (112527225646288336574289) (3472902372503434411366225) := rfl
  have hBridge3 : q11EdgeS004G014082F04LogY = N3.frac (-335450779767) (1863572475785) := rfl
  have hInt4 : (1863572475785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1863572475785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3472902372503434411366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-335450779767 : Int) * (-335450779767 : Int) * (3472902372503434411366225 : Int) = (112527225646288336574289 : Int) * 1863572475785 * 1863572475785 := rfl
  have hBridge8 : (q11EdgeS004G014082F04LogY * q11EdgeS004G014082F04LogY) = N3.frac (112527225646288336574289) (3472902372503434411366225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082F04LogY ^ 2) = (q11EdgeS004G014082F04LogY * q11EdgeS004G014082F04LogY) := pow_two q11EdgeS004G014082F04LogY
  have hBridge10 : (q11EdgeS004G014082F04LogY ^ 2) = N3.frac (112527225646288336574289) (3472902372503434411366225) := hBridge9.trans hBridge8
  have hInt11 : (3472902372503434411366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3472902372503434411366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12061050888939983507013819332919057455471070750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (112527225646288336574289 : Int) * (112527225646288336574289 : Int) * (12061050888939983507013819332919057455471070750625 : Int) = (12662376511650691546830109028011460716015855521 : Int) * 3472902372503434411366225 * 3472902372503434411366225 := rfl
  have hBridge15 : (q11EdgeS004G014082F04LogP1 * (q11EdgeS004G014082F04LogY ^ 2)) = N3.frac (12662376511650691546830109028011460716015855521) (12061050888939983507013819332919057455471070750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12061050888939983507013819332919057455471070750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12061050888939983507013819332919057455471070750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12662376511650691546830109028011460716015855521 : Int) * 12061050888939983507013819332919057455471070750625 = (12662376511650691546830109028011460716015855521 : Int) * 12061050888939983507013819332919057455471070750625 := rfl
  have hBridge19 : (q11EdgeS004G014082F04LogP1 * (q11EdgeS004G014082F04LogY ^ 2)) = q11EdgeS004G014082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082F04LogY ^ 2) 1 q11EdgeS004G014082F04LogP1 q11EdgeS004G014082F04LogP2 q11EdgeS004G014082F04LogP1_exact hBridge19
theorem q11EdgeS004G014082F04LogP3_exact : (q11EdgeS004G014082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G014082F04LogP3 := by
  have hBridge1 : q11EdgeS004G014082F04LogP3 = N3.frac (1424862098944778741887823312919038178719398096449988802423532707299569) (41886852247084325341880757171079314285694420573193902030010117642522640625) := rfl
  have hBridge2 : q11EdgeS004G014082F04LogP2 = N3.frac (12662376511650691546830109028011460716015855521) (12061050888939983507013819332919057455471070750625) := rfl
  have hBridge3 : q11EdgeS004G014082F04LogY = N3.frac (-335450779767) (1863572475785) := rfl
  have hInt4 : (1863572475785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1863572475785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3472902372503434411366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-335450779767 : Int) * (-335450779767 : Int) * (3472902372503434411366225 : Int) = (112527225646288336574289 : Int) * 1863572475785 * 1863572475785 := rfl
  have hBridge8 : (q11EdgeS004G014082F04LogY * q11EdgeS004G014082F04LogY) = N3.frac (112527225646288336574289) (3472902372503434411366225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082F04LogY ^ 2) = (q11EdgeS004G014082F04LogY * q11EdgeS004G014082F04LogY) := pow_two q11EdgeS004G014082F04LogY
  have hBridge10 : (q11EdgeS004G014082F04LogY ^ 2) = N3.frac (112527225646288336574289) (3472902372503434411366225) := hBridge9.trans hBridge8
  have hInt11 : (12061050888939983507013819332919057455471070750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3472902372503434411366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (41886852247084325341880757171079314285694420573193902030010117642522640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12662376511650691546830109028011460716015855521 : Int) * (112527225646288336574289 : Int) * (41886852247084325341880757171079314285694420573193902030010117642522640625 : Int) = (1424862098944778741887823312919038178719398096449988802423532707299569 : Int) * 12061050888939983507013819332919057455471070750625 * 3472902372503434411366225 := rfl
  have hBridge15 : (q11EdgeS004G014082F04LogP2 * (q11EdgeS004G014082F04LogY ^ 2)) = N3.frac (1424862098944778741887823312919038178719398096449988802423532707299569) (41886852247084325341880757171079314285694420573193902030010117642522640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (41886852247084325341880757171079314285694420573193902030010117642522640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (41886852247084325341880757171079314285694420573193902030010117642522640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1424862098944778741887823312919038178719398096449988802423532707299569 : Int) * 41886852247084325341880757171079314285694420573193902030010117642522640625 = (1424862098944778741887823312919038178719398096449988802423532707299569 : Int) * 41886852247084325341880757171079314285694420573193902030010117642522640625 := rfl
  have hBridge19 : (q11EdgeS004G014082F04LogP2 * (q11EdgeS004G014082F04LogY ^ 2)) = q11EdgeS004G014082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082F04LogY ^ 2) 2 q11EdgeS004G014082F04LogP2 q11EdgeS004G014082F04LogP3 q11EdgeS004G014082F04LogP2_exact hBridge19
theorem q11EdgeS004G014082F04LogP4_exact : (q11EdgeS004G014082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G014082F04LogP4 := by
  have hBridge1 : q11EdgeS004G014082F04LogP4 = N3.frac (160335778922803135838399057616838882388816571261791514512608593998263083263246677469546181441) (145468948545599966368832328780607930049908259992491680197488346376403711360610611970844400937890625) := rfl
  have hBridge2 : q11EdgeS004G014082F04LogP3 = N3.frac (1424862098944778741887823312919038178719398096449988802423532707299569) (41886852247084325341880757171079314285694420573193902030010117642522640625) := rfl
  have hBridge3 : q11EdgeS004G014082F04LogY = N3.frac (-335450779767) (1863572475785) := rfl
  have hInt4 : (1863572475785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1863572475785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3472902372503434411366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-335450779767 : Int) * (-335450779767 : Int) * (3472902372503434411366225 : Int) = (112527225646288336574289 : Int) * 1863572475785 * 1863572475785 := rfl
  have hBridge8 : (q11EdgeS004G014082F04LogY * q11EdgeS004G014082F04LogY) = N3.frac (112527225646288336574289) (3472902372503434411366225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082F04LogY ^ 2) = (q11EdgeS004G014082F04LogY * q11EdgeS004G014082F04LogY) := pow_two q11EdgeS004G014082F04LogY
  have hBridge10 : (q11EdgeS004G014082F04LogY ^ 2) = N3.frac (112527225646288336574289) (3472902372503434411366225) := hBridge9.trans hBridge8
  have hInt11 : (41886852247084325341880757171079314285694420573193902030010117642522640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3472902372503434411366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (145468948545599966368832328780607930049908259992491680197488346376403711360610611970844400937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1424862098944778741887823312919038178719398096449988802423532707299569 : Int) * (112527225646288336574289 : Int) * (145468948545599966368832328780607930049908259992491680197488346376403711360610611970844400937890625 : Int) = (160335778922803135838399057616838882388816571261791514512608593998263083263246677469546181441 : Int) * 41886852247084325341880757171079314285694420573193902030010117642522640625 * 3472902372503434411366225 := rfl
  have hBridge15 : (q11EdgeS004G014082F04LogP3 * (q11EdgeS004G014082F04LogY ^ 2)) = N3.frac (160335778922803135838399057616838882388816571261791514512608593998263083263246677469546181441) (145468948545599966368832328780607930049908259992491680197488346376403711360610611970844400937890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (145468948545599966368832328780607930049908259992491680197488346376403711360610611970844400937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (145468948545599966368832328780607930049908259992491680197488346376403711360610611970844400937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (160335778922803135838399057616838882388816571261791514512608593998263083263246677469546181441 : Int) * 145468948545599966368832328780607930049908259992491680197488346376403711360610611970844400937890625 = (160335778922803135838399057616838882388816571261791514512608593998263083263246677469546181441 : Int) * 145468948545599966368832328780607930049908259992491680197488346376403711360610611970844400937890625 := rfl
  have hBridge19 : (q11EdgeS004G014082F04LogP3 * (q11EdgeS004G014082F04LogY ^ 2)) = q11EdgeS004G014082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082F04LogY ^ 2) 3 q11EdgeS004G014082F04LogP3 q11EdgeS004G014082F04LogP4 q11EdgeS004G014082F04LogP3_exact hBridge19
theorem q11EdgeS004G014082F04LogP5_exact : (q11EdgeS004G014082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G014082F04LogP5 := by
  have hBridge1 : q11EdgeS004G014082F04LogP5 = N3.frac (18042140374019669950554479654616574635968183076988899434850810780412845891925604917219706770390594660966179169570449) (505199456529594147848555812884082407753185795604599963004005272531343228931561898060658576091050597766899805112775869140625) := rfl
  have hBridge2 : q11EdgeS004G014082F04LogP4 = N3.frac (160335778922803135838399057616838882388816571261791514512608593998263083263246677469546181441) (145468948545599966368832328780607930049908259992491680197488346376403711360610611970844400937890625) := rfl
  have hBridge3 : q11EdgeS004G014082F04LogY = N3.frac (-335450779767) (1863572475785) := rfl
  have hInt4 : (1863572475785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1863572475785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3472902372503434411366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-335450779767 : Int) * (-335450779767 : Int) * (3472902372503434411366225 : Int) = (112527225646288336574289 : Int) * 1863572475785 * 1863572475785 := rfl
  have hBridge8 : (q11EdgeS004G014082F04LogY * q11EdgeS004G014082F04LogY) = N3.frac (112527225646288336574289) (3472902372503434411366225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082F04LogY ^ 2) = (q11EdgeS004G014082F04LogY * q11EdgeS004G014082F04LogY) := pow_two q11EdgeS004G014082F04LogY
  have hBridge10 : (q11EdgeS004G014082F04LogY ^ 2) = N3.frac (112527225646288336574289) (3472902372503434411366225) := hBridge9.trans hBridge8
  have hInt11 : (145468948545599966368832328780607930049908259992491680197488346376403711360610611970844400937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3472902372503434411366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (505199456529594147848555812884082407753185795604599963004005272531343228931561898060658576091050597766899805112775869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (160335778922803135838399057616838882388816571261791514512608593998263083263246677469546181441 : Int) * (112527225646288336574289 : Int) * (505199456529594147848555812884082407753185795604599963004005272531343228931561898060658576091050597766899805112775869140625 : Int) = (18042140374019669950554479654616574635968183076988899434850810780412845891925604917219706770390594660966179169570449 : Int) * 145468948545599966368832328780607930049908259992491680197488346376403711360610611970844400937890625 * 3472902372503434411366225 := rfl
  have hBridge15 : (q11EdgeS004G014082F04LogP4 * (q11EdgeS004G014082F04LogY ^ 2)) = N3.frac (18042140374019669950554479654616574635968183076988899434850810780412845891925604917219706770390594660966179169570449) (505199456529594147848555812884082407753185795604599963004005272531343228931561898060658576091050597766899805112775869140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (505199456529594147848555812884082407753185795604599963004005272531343228931561898060658576091050597766899805112775869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (505199456529594147848555812884082407753185795604599963004005272531343228931561898060658576091050597766899805112775869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18042140374019669950554479654616574635968183076988899434850810780412845891925604917219706770390594660966179169570449 : Int) * 505199456529594147848555812884082407753185795604599963004005272531343228931561898060658576091050597766899805112775869140625 = (18042140374019669950554479654616574635968183076988899434850810780412845891925604917219706770390594660966179169570449 : Int) * 505199456529594147848555812884082407753185795604599963004005272531343228931561898060658576091050597766899805112775869140625 := rfl
  have hBridge19 : (q11EdgeS004G014082F04LogP4 * (q11EdgeS004G014082F04LogY ^ 2)) = q11EdgeS004G014082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082F04LogY ^ 2) 4 q11EdgeS004G014082F04LogP4 q11EdgeS004G014082F04LogP5 q11EdgeS004G014082F04LogP4_exact hBridge19
theorem q11EdgeS004G014082F04LogP6_exact : (q11EdgeS004G014082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G014082F04LogP6 := by
  have hBridge1 : q11EdgeS004G014082F04LogP6 = N3.frac (2030232001009320445516775683721400752352867135815303030093877623441890877635955064570636210357171540647199635751727373005178388096307585761) (1754508391169073195281081184198253184585271730908082389790900795735446150571413429868473566264423057600445663349419167292986153445749965722900390625) := rfl
  have hBridge2 : q11EdgeS004G014082F04LogP5 = N3.frac (18042140374019669950554479654616574635968183076988899434850810780412845891925604917219706770390594660966179169570449) (505199456529594147848555812884082407753185795604599963004005272531343228931561898060658576091050597766899805112775869140625) := rfl
  have hBridge3 : q11EdgeS004G014082F04LogY = N3.frac (-335450779767) (1863572475785) := rfl
  have hInt4 : (1863572475785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1863572475785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3472902372503434411366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-335450779767 : Int) * (-335450779767 : Int) * (3472902372503434411366225 : Int) = (112527225646288336574289 : Int) * 1863572475785 * 1863572475785 := rfl
  have hBridge8 : (q11EdgeS004G014082F04LogY * q11EdgeS004G014082F04LogY) = N3.frac (112527225646288336574289) (3472902372503434411366225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082F04LogY ^ 2) = (q11EdgeS004G014082F04LogY * q11EdgeS004G014082F04LogY) := pow_two q11EdgeS004G014082F04LogY
  have hBridge10 : (q11EdgeS004G014082F04LogY ^ 2) = N3.frac (112527225646288336574289) (3472902372503434411366225) := hBridge9.trans hBridge8
  have hInt11 : (505199456529594147848555812884082407753185795604599963004005272531343228931561898060658576091050597766899805112775869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3472902372503434411366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1754508391169073195281081184198253184585271730908082389790900795735446150571413429868473566264423057600445663349419167292986153445749965722900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18042140374019669950554479654616574635968183076988899434850810780412845891925604917219706770390594660966179169570449 : Int) * (112527225646288336574289 : Int) * (1754508391169073195281081184198253184585271730908082389790900795735446150571413429868473566264423057600445663349419167292986153445749965722900390625 : Int) = (2030232001009320445516775683721400752352867135815303030093877623441890877635955064570636210357171540647199635751727373005178388096307585761 : Int) * 505199456529594147848555812884082407753185795604599963004005272531343228931561898060658576091050597766899805112775869140625 * 3472902372503434411366225 := rfl
  have hBridge15 : (q11EdgeS004G014082F04LogP5 * (q11EdgeS004G014082F04LogY ^ 2)) = N3.frac (2030232001009320445516775683721400752352867135815303030093877623441890877635955064570636210357171540647199635751727373005178388096307585761) (1754508391169073195281081184198253184585271730908082389790900795735446150571413429868473566264423057600445663349419167292986153445749965722900390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1754508391169073195281081184198253184585271730908082389790900795735446150571413429868473566264423057600445663349419167292986153445749965722900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1754508391169073195281081184198253184585271730908082389790900795735446150571413429868473566264423057600445663349419167292986153445749965722900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2030232001009320445516775683721400752352867135815303030093877623441890877635955064570636210357171540647199635751727373005178388096307585761 : Int) * 1754508391169073195281081184198253184585271730908082389790900795735446150571413429868473566264423057600445663349419167292986153445749965722900390625 = (2030232001009320445516775683721400752352867135815303030093877623441890877635955064570636210357171540647199635751727373005178388096307585761 : Int) * 1754508391169073195281081184198253184585271730908082389790900795735446150571413429868473566264423057600445663349419167292986153445749965722900390625 := rfl
  have hBridge19 : (q11EdgeS004G014082F04LogP5 * (q11EdgeS004G014082F04LogY ^ 2)) = q11EdgeS004G014082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082F04LogY ^ 2) 5 q11EdgeS004G014082F04LogP5 q11EdgeS004G014082F04LogP6 q11EdgeS004G014082F04LogP5_exact hBridge19
def q11EdgeS004G014082F04LogPositive : QI := ⟨((4172546712035 : Rat) / 1099511627776), ((4172546712985 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G014082F04LogPositive_exact : logPos q11EdgeS004G014082F04LogArgument q11EdgeS004G014082F04LogK = q11EdgeS004G014082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G014082F04LogArgument q11EdgeS004G014082F04LogK q11EdgeS004G014082F04LogDown q11EdgeS004G014082F04LogUp q11EdgeS004G014082F04LogY q11EdgeS004G014082F04LogH0 q11EdgeS004G014082F04LogP6 q11EdgeS004G014082F04LogPositive
    q11EdgeS004G014082F04LogDown_exact q11EdgeS004G014082F04LogUp_exact q11EdgeS004G014082F04LogY_exact q11EdgeS004G014082F04LogH0_exact q11EdgeS004G014082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082F04LogDown = N3.frac (764060848009) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G014082F04LogUp = N3.frac (382030424005) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G014082F04LogY = N3.frac (-335450779767) (1863572475785) := rfl
  have hBridge7 : q11EdgeS004G014082F04LogH0 = N3.frac (39328863284396417570219345969371341748146277482004912307226920205924480526797331816233250491945108847656695166971725504575068) (38900358152778749384338797592074345396995306261554197151308405984913428627730266150670710359010896028051284993683741923828125) := rfl
  have hBridge8 : q11EdgeS004G014082F04LogP6 = N3.frac (2030232001009320445516775683721400752352867135815303030093877623441890877635955064570636210357171540647199635751727373005178388096307585761) (1754508391169073195281081184198253184585271730908082389790900795735446150571413429868473566264423057600445663349419167292986153445749965722900390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (764060848009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 764060848008 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G014082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1863572475785 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1863572475784 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-335450779767 : Int) * 1 < (0 : Int) * 1863572475785 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 335450779766 rfl
  have hBridge16 : q11EdgeS004G014082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G014082F04LogY) = N3.frac (335450779767) (1863572475785) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-335450779767) (1863572475785))
  have hInt18 : (1863572475785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (38900358152778749384338797592074345396995306261554197151308405984913428627730266150670710359010896028051284993683741923828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (72493636751697103267508297533891984345261761589868867947221800393387029546672187195582397542026581694786755984629829024291377791064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-335450779767 : Int) * (39328863284396417570219345969371341748146277482004912307226920205924480526797331816233250491945108847656695166971725504575068 : Int) * (72493636751697103267508297533891984345261761589868867947221800393387029546672187195582397542026581694786755984629829024291377791064453125 : Int) = (-13192897856100514957871419082654365088198709708116901143983725452491255205828571896930482226276023115508129204478885584551188086587049156 : Int) * 1863572475785 * 38900358152778749384338797592074345396995306261554197151308405984913428627730266150670710359010896028051284993683741923828125 := rfl
  have hBridge22 : (q11EdgeS004G014082F04LogY * q11EdgeS004G014082F04LogH0) = N3.frac (-13192897856100514957871419082654365088198709708116901143983725452491255205828571896930482226276023115508129204478885584551188086587049156) (72493636751697103267508297533891984345261761589868867947221800393387029546672187195582397542026581694786755984629829024291377791064453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (72493636751697103267508297533891984345261761589868867947221800393387029546672187195582397542026581694786755984629829024291377791064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72493636751697103267508297533891984345261761589868867947221800393387029546672187195582397542026581694786755984629829024291377791064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-13192897856100514957871419082654365088198709708116901143983725452491255205828571896930482226276023115508129204478885584551188086587049156 : Int) * (72493636751697103267508297533891984345261761589868867947221800393387029546672187195582397542026581694786755984629829024291377791064453125 : Int) = (-26385795712201029915742838165308730176397419416233802287967450904982510411657143793860964452552046231016258408957771169102376173174098312 : Int) * 1 * 72493636751697103267508297533891984345261761589868867947221800393387029546672187195582397542026581694786755984629829024291377791064453125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G014082F04LogY * q11EdgeS004G014082F04LogH0)) = N3.frac (-26385795712201029915742838165308730176397419416233802287967450904982510411657143793860964452552046231016258408957771169102376173174098312) (72493636751697103267508297533891984345261761589868867947221800393387029546672187195582397542026581694786755984629829024291377791064453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1863572475785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1754508391169073195281081184198253184585271730908082389790900795735446150571413429868473566264423057600445663349419167292986153445749965722900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3269653546316506965053845241407918307469835438015347405409388404374031952701916817946789750802219131417102186167443713133923302442620172308304368227974853515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (335450779767 : Int) * (2030232001009320445516775683721400752352867135815303030093877623441890877635955064570636210357171540647199635751727373005178388096307585761 : Int) * (3269653546316506965053845241407918307469835438015347405409388404374031952701916817946789750802219131417102186167443713133923302442620172308304368227974853515625 : Int) = (681042907846493274483378242383968450762269740647391294736389115996255093315905107965992751815599034890683853657835318491785556415842530337004676097687 : Int) * 1863572475785 * 1754508391169073195281081184198253184585271730908082389790900795735446150571413429868473566264423057600445663349419167292986153445749965722900390625 := rfl
  have hBridge32 : ((-q11EdgeS004G014082F04LogY) * q11EdgeS004G014082F04LogP6) = N3.frac (681042907846493274483378242383968450762269740647391294736389115996255093315905107965992751815599034890683853657835318491785556415842530337004676097687) (3269653546316506965053845241407918307469835438015347405409388404374031952701916817946789750802219131417102186167443713133923302442620172308304368227974853515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1863572475785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1863572475785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3472902372503434411366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-335450779767 : Int) * (-335450779767 : Int) * (3472902372503434411366225 : Int) = (112527225646288336574289 : Int) * 1863572475785 * 1863572475785 := rfl
  have hBridge37 : (q11EdgeS004G014082F04LogY * q11EdgeS004G014082F04LogY) = N3.frac (112527225646288336574289) (3472902372503434411366225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G014082F04LogY ^ 2) = (q11EdgeS004G014082F04LogY * q11EdgeS004G014082F04LogY) := pow_two q11EdgeS004G014082F04LogY
  have hBridge39 : (q11EdgeS004G014082F04LogY ^ 2) = N3.frac (112527225646288336574289) (3472902372503434411366225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3472902372503434411366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3472902372503434411366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3472902372503434411366225 - (112527225646288336574289 : Int) * 1) * (3472902372503434411366225 : Int) = (3360375146857146074791936 : Int) * 1 * 3472902372503434411366225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G014082F04LogY ^ 2)) = N3.frac (3360375146857146074791936) (3472902372503434411366225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3269653546316506965053845241407918307469835438015347405409388404374031952701916817946789750802219131417102186167443713133923302442620172308304368227974853515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3472902372503434411366225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3163711886307698121161556857132117181938903298028359106656227201993906416473496837873817472026980818624364268362154969141847829481763409729544624537600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3360375146857146074791936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (681042907846493274483378242383968450762269740647391294736389115996255093315905107965992751815599034890683853657835318491785556415842530337004676097687 : Int) * 3472902372503434411366225 * (3163711886307698121161556857132117181938903298028359106656227201993906416473496837873817472026980818624364268362154969141847829481763409729544624537600000000000 : Int) = (681042907846493274483378242383968450762269740647391294736389115996255093315905107965992751815599034890683853657835318491785556415842530337004676097687 : Int) * 3269653546316506965053845241407918307469835438015347405409388404374031952701916817946789750802219131417102186167443713133923302442620172308304368227974853515625 * (3360375146857146074791936 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G014082F04LogY) * q11EdgeS004G014082F04LogP6) / ((1 : Rat) - (q11EdgeS004G014082F04LogY ^ 2))) = N3.frac (681042907846493274483378242383968450762269740647391294736389115996255093315905107965992751815599034890683853657835318491785556415842530337004676097687) (3163711886307698121161556857132117181938903298028359106656227201993906416473496837873817472026980818624364268362154969141847829481763409729544624537600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3163711886307698121161556857132117181938903298028359106656227201993906416473496837873817472026980818624364268362154969141847829481763409729544624537600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1581855943153849060580778428566058590969451649014179553328113600996953208236748418936908736013490409312182134181077484570923914740881704864772312268800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (681042907846493274483378242383968450762269740647391294736389115996255093315905107965992751815599034890683853657835318491785556415842530337004676097687 : Int) * (1581855943153849060580778428566058590969451649014179553328113600996953208236748418936908736013490409312182134181077484570923914740881704864772312268800000000000 : Int) = (681042907846493274483378242383968450762269740647391294736389115996255093315905107965992751815599034890683853657835318491785556415842530337004676097687 : Int) * 1 * 3163711886307698121161556857132117181938903298028359106656227201993906416473496837873817472026980818624364268362154969141847829481763409729544624537600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G014082F04LogY) * q11EdgeS004G014082F04LogP6) / ((1 : Rat) - (q11EdgeS004G014082F04LogY ^ 2)))) = N3.frac (681042907846493274483378242383968450762269740647391294736389115996255093315905107965992751815599034890683853657835318491785556415842530337004676097687) (1581855943153849060580778428566058590969451649014179553328113600996953208236748418936908736013490409312182134181077484570923914740881704864772312268800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS004G014082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS004G014082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G014082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G014082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((382030424005 : Int) * 1099511627776 - (764060848009 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G014082F04LogUp - q11EdgeS004G014082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (764060848009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (764060848009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (764060848009 : Int) = (1 : Int) * 1099511627776 * (764060848009 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G014082F04LogUp - q11EdgeS004G014082F04LogDown) / q11EdgeS004G014082F04LogDown) = N3.frac (1) (764060848009) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (72493636751697103267508297533891984345261761589868867947221800393387029546672187195582397542026581694786755984629829024291377791064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1581855943153849060580778428566058590969451649014179553328113600996953208236748418936908736013490409312182134181077484570923914740881704864772312268800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (24360581524569275532943987799917302300929555394818365121252949455353079406845925651628394534607752303407604866388593262392228287009578254917493608939520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-26385795712201029915742838165308730176397419416233802287967450904982510411657143793860964452552046231016258408957771169102376173174098312 : Int) * 1581855943153849060580778428566058590969451649014179553328113600996953208236748418936908736013490409312182134181077484570923914740881704864772312268800000000000 - (681042907846493274483378242383968450762269740647391294736389115996255093315905107965992751815599034890683853657835318491785556415842530337004676097687 : Int) * 72493636751697103267508297533891984345261761589868867947221800393387029546672187195582397542026581694786755984629829024291377791064453125) * (24360581524569275532943987799917302300929555394818365121252949455353079406845925651628394534607752303407604866388593262392228287009578254917493608939520000000000 : Int) = (-8866617224621079891779967997281710498308268679614574825059365850752040984715947608679219295503577901564588290481885167292735867835468089612668508759834992785583 : Int) * 72493636751697103267508297533891984345261761589868867947221800393387029546672187195582397542026581694786755984629829024291377791064453125 * 1581855943153849060580778428566058590969451649014179553328113600996953208236748418936908736013490409312182134181077484570923914740881704864772312268800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G014082F04LogY * q11EdgeS004G014082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G014082F04LogY) * q11EdgeS004G014082F04LogP6) / ((1 : Rat) - (q11EdgeS004G014082F04LogY ^ 2))))) = N3.frac (-8866617224621079891779967997281710498308268679614574825059365850752040984715947608679219295503577901564588290481885167292735867835468089612668508759834992785583) (24360581524569275532943987799917302300929555394818365121252949455353079406845925651628394534607752303407604866388593262392228287009578254917493608939520000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G014082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (24360581524569275532943987799917302300929555394818365121252949455353079406845925651628394534607752303407604866388593262392228287009578254917493608939520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1189481519754359156882030654292837026412575947012615484436179172624662080412398713458417701885144155439824456366630530390245521826639563228393242624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-8866617224621079891779967997281710498308268679614574825059365850752040984715947608679219295503577901564588290481885167292735867835468089612668508759834992785583 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 24360581524569275532943987799917302300929555394818365121252949455353079406845925651628394534607752303407604866388593262392228287009578254917493608939520000000000) * (1189481519754359156882030654292837026412575947012615484436179172624662080412398713458417701885144155439824456366630530390245521826639563228393242624000000000000000000000 : Int) = (4513974276304406472956872309921673652031256302112001914287721698106224483365295840015466854703228025166585127012602083933462766822437360322934156397537921997977253019373 : Int) * 24360581524569275532943987799917302300929555394818365121252949455353079406845925651628394534607752303407604866388593262392228287009578254917493608939520000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G014082F04LogY * q11EdgeS004G014082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G014082F04LogY) * q11EdgeS004G014082F04LogP6) / ((1 : Rat) - (q11EdgeS004G014082F04LogY ^ 2))))) + ((q11EdgeS004G014082F04LogK : Rat) * L2.lo)) = N3.frac (4513974276304406472956872309921673652031256302112001914287721698106224483365295840015466854703228025166585127012602083933462766822437360322934156397537921997977253019373) (1189481519754359156882030654292837026412575947012615484436179172624662080412398713458417701885144155439824456366630530390245521826639563228393242624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (72493636751697103267508297533891984345261761589868867947221800393387029546672187195582397542026581694786755984629829024291377791064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1581855943153849060580778428566058590969451649014179553328113600996953208236748418936908736013490409312182134181077484570923914740881704864772312268800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (121802907622846377664719938999586511504647776974091825606264747276765397034229628258141972673038761517038024331942966311961141435047891274587468044697600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-26385795712201029915742838165308730176397419416233802287967450904982510411657143793860964452552046231016258408957771169102376173174098312 : Int) * 1581855943153849060580778428566058590969451649014179553328113600996953208236748418936908736013490409312182134181077484570923914740881704864772312268800000000000 + (681042907846493274483378242383968450762269740647391294736389115996255093315905107965992751815599034890683853657835318491785556415842530337004676097687 : Int) * 72493636751697103267508297533891984345261761589868867947221800393387029546672187195582397542026581694786755984629829024291377791064453125) * (121802907622846377664719938999586511504647776974091825606264747276765397034229628258141972673038761517038024331942966311961141435047891274587468044697600000000000 : Int) = (-44333086018224791650539875715968303164410201980683334065598569864356281060156453672746709850755005728220690079244112373157040291442364760023592871900454844884117 : Int) * 72493636751697103267508297533891984345261761589868867947221800393387029546672187195582397542026581694786755984629829024291377791064453125 * 1581855943153849060580778428566058590969451649014179553328113600996953208236748418936908736013490409312182134181077484570923914740881704864772312268800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G014082F04LogY * q11EdgeS004G014082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G014082F04LogY) * q11EdgeS004G014082F04LogP6) / ((1 : Rat) - (q11EdgeS004G014082F04LogY ^ 2))))) = N3.frac (-44333086018224791650539875715968303164410201980683334065598569864356281060156453672746709850755005728220690079244112373157040291442364760023592871900454844884117) (121802907622846377664719938999586511504647776974091825606264747276765397034229628258141972673038761517038024331942966311961141435047891274587468044697600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (121802907622846377664719938999586511504647776974091825606264747276765397034229628258141972673038761517038024331942966311961141435047891274587468044697600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (764060848009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (121802907622846377664719938999586511504647776974091825606264747276765397034229628258141972673038761517038024331942966311961141435047891274587468044697600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-44333086018224791650539875715968303164410201980683334065598569864356281060156453672746709850755005728220690079244112373157040291442364760023592871900454844884117 : Int) * 764060848009 + (1 : Int) * 121802907622846377664719938999586511504647776974091825606264747276765397034229628258141972673038761517038024331942966311961141435047891274587468044697600000000000) * (121802907622846377664719938999586511504647776974091825606264747276765397034229628258141972673038761517038024331942966311961141435047891274587468044697600000000000 : Int) = (-44333086018065376457443354637679979131224049776211299127441597958942208593341561012741055962940443755425157302825920311385306585547758394743642767734054844884117 : Int) * 121802907622846377664719938999586511504647776974091825606264747276765397034229628258141972673038761517038024331942966311961141435047891274587468044697600000000000 * 764060848009 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G014082F04LogY * q11EdgeS004G014082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G014082F04LogY) * q11EdgeS004G014082F04LogP6) / ((1 : Rat) - (q11EdgeS004G014082F04LogY ^ 2))))) + ((q11EdgeS004G014082F04LogUp - q11EdgeS004G014082F04LogDown) / q11EdgeS004G014082F04LogDown)) = N3.frac (-44333086018065376457443354637679979131224049776211299127441597958942208593341561012741055962940443755425157302825920311385306585547758394743642767734054844884117) (121802907622846377664719938999586511504647776974091825606264747276765397034229628258141972673038761517038024331942966311961141435047891274587468044697600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G014082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (121802907622846377664719938999586511504647776974091825606264747276765397034229628258141972673038761517038024331942966311961141435047891274587468044697600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1189481519754359156882030654292837026412575947012615484436179172624662080412398713458417701885144155439824456366630530390245521826639563228393242624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-44333086018065376457443354637679979131224049776211299127441597958942208593341561012741055962940443755425157302825920311385306585547758394743642767734054844884117 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 121802907622846377664719938999586511504647776974091825606264747276765397034229628258141972673038761517038024331942966311961141435047891274587468044697600000000000) * (1189481519754359156882030654292837026412575947012615484436179172624662080412398713458417701885144155439824456366630530390245521826639563228393242624000000000000000000000 : Int) = (4513974277330187947587607688773877281194397056563750879784627146901757171684395112616205457210872786123095244059689370009445197482801030744725822654133698039884702318867 : Int) * 121802907622846377664719938999586511504647776974091825606264747276765397034229628258141972673038761517038024331942966311961141435047891274587468044697600000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G014082F04LogY * q11EdgeS004G014082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G014082F04LogY) * q11EdgeS004G014082F04LogP6) / ((1 : Rat) - (q11EdgeS004G014082F04LogY ^ 2))))) + ((q11EdgeS004G014082F04LogUp - q11EdgeS004G014082F04LogDown) / q11EdgeS004G014082F04LogDown)) + ((q11EdgeS004G014082F04LogK : Rat) * L2.hi)) = N3.frac (4513974277330187947587607688773877281194397056563750879784627146901757171684395112616205457210872786123095244059689370009445197482801030744725822654133698039884702318867) (1189481519754359156882030654292837026412575947012615484436179172624662080412398713458417701885144155439824456366630530390245521826639563228393242624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1189481519754359156882030654292837026412575947012615484436179172624662080412398713458417701885144155439824456366630530390245521826639563228393242624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4172546712035 : Int) * 1189481519754359156882030654292837026412575947012615484436179172624662080412398713458417701885144155439824456366630530390245521826639563228393242624000000000000000000000 ≤ (4513974276304406472956872309921673652031256302112001914287721698106224483365295840015466854703228025166585127012602083933462766822437360322934156397537921997977253019373 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1003345855749848384103659597237006483210531194612793362069293484944034794822352736822060360177411854732283299584326091099092386785257058343068994844487646751818092904448 rfl
  have hInt115 : (4513974276304406472956872309921673652031256302112001914287721698106224483365295840015466854703228025166585127012602083933462766822437360322934156397537921997977253019373 : Int) * 1099511627776 < ((4172546712035 : Int)+1) * 1189481519754359156882030654292837026412575947012615484436179172624662080412398713458417701885144155439824456366630530390245521826639563228393242624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 186135664004510772778371057055830543202044752399822122366885687680627285590045976636357341707732300707541156782304439291153135041382504885324247779512353248181907095551 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G014082F04LogY * q11EdgeS004G014082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G014082F04LogY) * q11EdgeS004G014082F04LogP6) / ((1 : Rat) - (q11EdgeS004G014082F04LogY ^ 2))))) + ((q11EdgeS004G014082F04LogK : Rat) * L2.lo))) = N3.frac (4172546712035) 1099511627776 := root129_rdn_cert (4172546712035 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1189481519754359156882030654292837026412575947012615484436179172624662080412398713458417701885144155439824456366630530390245521826639563228393242624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4172546712985 : Int)-1) * 1189481519754359156882030654292837026412575947012615484436179172624662080412398713458417701885144155439824456366630530390245521826639563228393242624000000000000000000000 < (4513974277330187947587607688773877281194397056563750879784627146901757171684395112616205457210872786123095244059689370009445197482801030744725822654133698039884702318867 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44042522568513424755027499114224005523180983267269328075223394889823010831631447843587874426457880994102560609574704509602042902451022738835956952089617978656966049791 rfl
  have hInt119 : (4513974277330187947587607688773877281194397056563750879784627146901757171684395112616205457210872786123095244059689370009445197482801030744725822654133698039884702318867 : Int) * 1099511627776 ≤ (4172546712985 : Int) * 1189481519754359156882030654292837026412575947012615484436179172624662080412398713458417701885144155439824456366630530390245521826639563228393242624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1145438997185845732127003155178613020889394963745346156360955777734839069580767265614829827458686274445721895757055825880643478924188540489557285671910382021343033950208 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G014082F04LogY * q11EdgeS004G014082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G014082F04LogY) * q11EdgeS004G014082F04LogP6) / ((1 : Rat) - (q11EdgeS004G014082F04LogY ^ 2))))) + ((q11EdgeS004G014082F04LogUp - q11EdgeS004G014082F04LogDown) / q11EdgeS004G014082F04LogDown)) + ((q11EdgeS004G014082F04LogK : Rat) * L2.hi))) = N3.frac (4172546712985) 1099511627776 := root129_rup_cert (4172546712985 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G014082F04LogPositive.lo = N3.frac (4172546712035) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G014082F04LogPositive.hi = N3.frac (4172546712985) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4172546712035 : Int) * 1099511627776 = (4172546712035 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G014082F04LogY * q11EdgeS004G014082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G014082F04LogY) * q11EdgeS004G014082F04LogP6) / ((1 : Rat) - (q11EdgeS004G014082F04LogY ^ 2))))) + ((q11EdgeS004G014082F04LogK : Rat) * L2.lo))) = q11EdgeS004G014082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4172546712985 : Int) * 1099511627776 = (4172546712985 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G014082F04LogY * q11EdgeS004G014082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G014082F04LogY) * q11EdgeS004G014082F04LogP6) / ((1 : Rat) - (q11EdgeS004G014082F04LogY ^ 2))))) + ((q11EdgeS004G014082F04LogUp - q11EdgeS004G014082F04LogDown) / q11EdgeS004G014082F04LogDown)) + ((q11EdgeS004G014082F04LogK : Rat) * L2.hi))) = q11EdgeS004G014082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G014082F04LogValue : QI := ⟨((4172546712035 : Rat) / 1099511627776), ((4172546712985 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G014082F04LogValue_exact : logI q11EdgeS004G014082F04LogArgument = q11EdgeS004G014082F04LogValue := by
  refine q11LogI082_exact q11EdgeS004G014082F04LogArgument q11EdgeS004G014082F04LogK q11EdgeS004G014082F04LogPositive q11EdgeS004G014082F04LogValue q11EdgeS004G014082F04LogK_exact q11EdgeS004G014082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082F04LogArgument = N3.frac (1396520905118268910072449279017449050103210681) (31400701299075361992158195195706792025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (31400701299075361992158195195706792025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31400701299075361992158195195706792024999999 rfl
  have hInt7 : (0 : Int) * 31400701299075361992158195195706792025000000 < (1396520905118268910072449279017449050103210681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1396520905118268910072449279017449050103210680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G014082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G014082F04LogPositive.lo = N3.frac (4172546712035) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G014082F04LogPositive.hi = N3.frac (4172546712985) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G014082F04LogValue.lo = N3.frac (4172546712035) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G014082F04LogValue.hi = N3.frac (4172546712985) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4172546712035 : Int) * 1099511627776 = (4172546712035 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G014082F04LogPositive.lo = q11EdgeS004G014082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4172546712985 : Int) * 1099511627776 = (4172546712985 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G014082F04LogPositive.hi = q11EdgeS004G014082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G014082F04AtanMagnitude : Rat := ((37157682241365141499541 : Rat) / 3978386050650000000000)
def q11EdgeS004G014082F04AtanReduced : Rat := ((3978386050650000000000 : Rat) / 37157682241365141499541)
def q11EdgeS004G014082F04AtanRatio : Rat := ((3978386050650000000000 : Rat) / 37157682241365141499541)
def q11EdgeS004G014082F04AtanDown : Rat := ((117722136005 : Rat) / 1099511627776)
def q11EdgeS004G014082F04AtanUp : Rat := ((58861068003 : Rat) / 549755813888)
def q11EdgeS004G014082F04AtanIndex : Nat := 0
theorem q11EdgeS004G014082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G014082F04AtanArgument = q11EdgeS004G014082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G014082F04AtanArgument = N3.frac (37157682241365141499541) (3978386050650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3978386050650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3978386050649999999999 rfl
  have hInt5 : (0 : Int) * 3978386050650000000000 ≤ (37157682241365141499541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37157682241365141499541 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G014082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G014082F04AtanMagnitude = N3.frac (37157682241365141499541) (3978386050650000000000) := rfl
  have hInt8 : (3978386050650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3978386050650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (37157682241365141499541 : Int) * 3978386050650000000000 = (37157682241365141499541 : Int) * 3978386050650000000000 := rfl
  have hBridge11 : q11EdgeS004G014082F04AtanArgument = q11EdgeS004G014082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G014082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G014082F04AtanMagnitude = q11EdgeS004G014082F04AtanReduced := by
  have hBridge1 : q11EdgeS004G014082F04AtanMagnitude = N3.frac (37157682241365141499541) (3978386050650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3978386050650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3978386050649999999999 rfl
  have hInt5 : (1 : Int) * 3978386050650000000000 < (37157682241365141499541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33179296190715141499540 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G014082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3978386050650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37157682241365141499541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (37157682241365141499541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3978386050650000000000 * (37157682241365141499541 : Int) = (3978386050650000000000 : Int) * 1 * (37157682241365141499541 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G014082F04AtanMagnitude) = N3.frac (3978386050650000000000) (37157682241365141499541) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G014082F04AtanReduced = N3.frac (3978386050650000000000) (37157682241365141499541) := rfl
  have hInt14 : (37157682241365141499541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (37157682241365141499541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3978386050650000000000 : Int) * 37157682241365141499541 = (3978386050650000000000 : Int) * 37157682241365141499541 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G014082F04AtanMagnitude) = q11EdgeS004G014082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G014082F04AtanIndex_exact : atIdx q11EdgeS004G014082F04AtanReduced = q11EdgeS004G014082F04AtanIndex := by
  have hBridge1 : q11EdgeS004G014082F04AtanReduced = N3.frac (3978386050650000000000) (37157682241365141499541) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (37157682241365141499541 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37157682241365141499540 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3978386050650000000000 : Int) * 8 < (1 : Int) * 37157682241365141499541 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5330593836165141499540 rfl
  have hBridge13 : q11EdgeS004G014082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS004G014082F04AtanIndex]
theorem q11EdgeS004G014082F04AtanRatio_exact : (q11EdgeS004G014082F04AtanReduced - (q11EdgeS004G014082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G014082F04AtanReduced * ((q11EdgeS004G014082F04AtanIndex : Rat) / 4)) = q11EdgeS004G014082F04AtanRatio := by
  have hBridge1 : q11EdgeS004G014082F04AtanReduced = N3.frac (3978386050650000000000) (37157682241365141499541) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS004G014082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS004G014082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS004G014082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G014082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (37157682241365141499541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37157682241365141499541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3978386050650000000000 : Int) * 1 - (0 : Int) * 37157682241365141499541) * (37157682241365141499541 : Int) = (3978386050650000000000 : Int) * 37157682241365141499541 * 1 := rfl
  have hBridge16 : (q11EdgeS004G014082F04AtanReduced - ((q11EdgeS004G014082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (3978386050650000000000) (37157682241365141499541) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (37157682241365141499541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3978386050650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 37157682241365141499541 * 1 := rfl
  have hBridge22 : (q11EdgeS004G014082F04AtanReduced * ((q11EdgeS004G014082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G014082F04AtanReduced * ((q11EdgeS004G014082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (37157682241365141499541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37157682241365141499541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3978386050650000000000 : Int) * 1 * (37157682241365141499541 : Int) = (3978386050650000000000 : Int) * 37157682241365141499541 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G014082F04AtanReduced - ((q11EdgeS004G014082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G014082F04AtanReduced * ((q11EdgeS004G014082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3978386050650000000000) (37157682241365141499541) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G014082F04AtanRatio = N3.frac (3978386050650000000000) (37157682241365141499541) := rfl
  have hInt35 : (37157682241365141499541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (37157682241365141499541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3978386050650000000000 : Int) * 37157682241365141499541 = (3978386050650000000000 : Int) * 37157682241365141499541 := rfl
  have hBridge38 : ((q11EdgeS004G014082F04AtanReduced - ((q11EdgeS004G014082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G014082F04AtanReduced * ((q11EdgeS004G014082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G014082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G014082F04AtanDown_exact : rdn q11EdgeS004G014082F04AtanRatio = q11EdgeS004G014082F04AtanDown := by
  have hBridge1 : q11EdgeS004G014082F04AtanRatio = N3.frac (3978386050650000000000) (37157682241365141499541) := rfl
  have hInt2 : 0 < (37157682241365141499541 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (117722136005 : Int) * 37157682241365141499541 ≤ (3978386050650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22953058379364752926295 rfl
  have hInt4 : (3978386050650000000000 : Int) * 1099511627776 < ((117722136005 : Int)+1) * 37157682241365141499541 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14204623862000388573245 rfl
  have hBridge5 : (rdn q11EdgeS004G014082F04AtanRatio) = N3.frac (117722136005) 1099511627776 := root129_rdn_cert (117722136005 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G014082F04AtanDown = N3.frac (117722136005) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (117722136005 : Int) * 1099511627776 = (117722136005 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G014082F04AtanRatio) = q11EdgeS004G014082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G014082F04AtanUp_exact : rup q11EdgeS004G014082F04AtanRatio = q11EdgeS004G014082F04AtanUp := by
  have hBridge1 : q11EdgeS004G014082F04AtanRatio = N3.frac (3978386050650000000000) (37157682241365141499541) := rfl
  have hInt2 : 0 < (37157682241365141499541 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((117722136006 : Int)-1) * 37157682241365141499541 < (3978386050650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22953058379364752926294 rfl
  have hInt4 : (3978386050650000000000 : Int) * 1099511627776 ≤ (117722136006 : Int) * 37157682241365141499541 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14204623862000388573246 rfl
  have hBridge5 : (rup q11EdgeS004G014082F04AtanRatio) = N3.frac (117722136006) 1099511627776 := root129_rup_cert (117722136006 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G014082F04AtanUp = N3.frac (58861068003) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (117722136006 : Int) * 549755813888 = (58861068003 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G014082F04AtanRatio) = q11EdgeS004G014082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G014082F04AtanH0 : Rat := ((1782707851167134951692430544566418248532983126856899938541647613261787880989447376285492352781850086761926049570770333684793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS004G014082F04AtanH1 : Rat := ((490046809344267135855330396153724662792504813215598395855897954016515857736560510036787827865578591 : Rat) / (693 * 2 ^ 320))
def q11EdgeS004G014082F04AtanH2 : Rat := ((1214487728232126198872887575689134005365129927970464819414261380754801654893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G014082F04AtanH3 : Rat := ((143410711449631070091141525525025227058436513685199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G014082F04AtanH4 : Rat := ((13173457504010703465527711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G014082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G014082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G014082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G014082F04AtanP1 : Rat := ((13858501305579717360025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G014082F04AtanP2 : Rat := ((192058058436754730606211306882764355468000625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G014082F04AtanP3 : Rat := ((2661636853592871084679585468396008188954151811629395620690050015625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G014082F04AtanP4 : Rat := ((36886297810495894955838907381995723254161686405182875639695207464967064954468335000390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G014082F04AtanP5 : Rat := ((511188806364759630130433033283060509568889622627970755753683291598673800220754565753067732066149385468759765625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G014082F04AtanP6 : Rat := ((7084310740403758665474032881941312590719330619750298191014761864425345753604171874828707571663955306522157409056782149064062744140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G014082F04AtanH6_exact : hsum (-q11EdgeS004G014082F04AtanDown ^ 2) 6 0 = q11EdgeS004G014082F04AtanH6 := by
  have hBridge1 : q11EdgeS004G014082F04AtanDown = N3.frac (117722136005) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (117722136005 : Int) * (117722136005 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13858501305579717360025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G014082F04AtanDown * q11EdgeS004G014082F04AtanDown) = N3.frac (13858501305579717360025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F04AtanDown ^ 2) = (q11EdgeS004G014082F04AtanDown * q11EdgeS004G014082F04AtanDown) := pow_two q11EdgeS004G014082F04AtanDown
  have hBridge8 : (q11EdgeS004G014082F04AtanDown ^ 2) = N3.frac (13858501305579717360025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082F04AtanDown ^ 2)) = N3.frac (-13858501305579717360025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13858501305579717360025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G014082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G014082F04AtanH5_exact : hsum (-q11EdgeS004G014082F04AtanDown ^ 2) 5 1 = q11EdgeS004G014082F04AtanH5 := by
  have hBridge1 : q11EdgeS004G014082F04AtanDown = N3.frac (117722136005) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (117722136005 : Int) * (117722136005 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13858501305579717360025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G014082F04AtanDown * q11EdgeS004G014082F04AtanDown) = N3.frac (13858501305579717360025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F04AtanDown ^ 2) = (q11EdgeS004G014082F04AtanDown * q11EdgeS004G014082F04AtanDown) := pow_two q11EdgeS004G014082F04AtanDown
  have hBridge8 : (q11EdgeS004G014082F04AtanDown ^ 2) = N3.frac (13858501305579717360025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082F04AtanDown ^ 2)) = N3.frac (-13858501305579717360025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13858501305579717360025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-13858501305579717360025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G014082F04AtanDown ^ 2)) * q11EdgeS004G014082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G014082F04AtanDown ^ 2)) * q11EdgeS004G014082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G014082F04AtanDown ^ 2)) * q11EdgeS004G014082F04AtanH6)) = q11EdgeS004G014082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082F04AtanDown ^ 2) 5 0 q11EdgeS004G014082F04AtanH6 q11EdgeS004G014082F04AtanH5 q11EdgeS004G014082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4c9cc3901c89bd90 : q11EdgeS004G014082F04AtanH4 = N3.frac (13173457504010703465527711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G014082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F04AtanH4_exact : hsum (-q11EdgeS004G014082F04AtanDown ^ 2) 4 2 = q11EdgeS004G014082F04AtanH4 := by
  have hBridge1 : q11EdgeS004G014082F04AtanDown = N3.frac (117722136005) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (117722136005 : Int) * (117722136005 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13858501305579717360025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G014082F04AtanDown * q11EdgeS004G014082F04AtanDown) = N3.frac (13858501305579717360025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F04AtanDown ^ 2) = (q11EdgeS004G014082F04AtanDown * q11EdgeS004G014082F04AtanDown) := pow_two q11EdgeS004G014082F04AtanDown
  have hBridge8 : (q11EdgeS004G014082F04AtanDown ^ 2) = N3.frac (13858501305579717360025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082F04AtanDown ^ 2)) = N3.frac (-13858501305579717360025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13858501305579717360025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082F04AtanH4 = N3.frac (13173457504010703465527711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4c9cc3901c89bd90
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13858501305579717360025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-13858501305579717360025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G014082F04AtanDown ^ 2)) * q11EdgeS004G014082F04AtanH5) = N3.frac (-13858501305579717360025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-13858501305579717360025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13173457504010703465527711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G014082F04AtanDown ^ 2)) * q11EdgeS004G014082F04AtanH5)) = N3.frac (13173457504010703465527711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13173457504010703465527711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13173457504010703465527711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G014082F04AtanDown ^ 2)) * q11EdgeS004G014082F04AtanH5)) = q11EdgeS004G014082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082F04AtanDown ^ 2) 4 1 q11EdgeS004G014082F04AtanH5 q11EdgeS004G014082F04AtanH4 q11EdgeS004G014082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_06e6f0d76b0bec35 : q11EdgeS004G014082F04AtanH3 = N3.frac (143410711449631070091141525525025227058436513685199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G014082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F04AtanH3_exact : hsum (-q11EdgeS004G014082F04AtanDown ^ 2) 3 3 = q11EdgeS004G014082F04AtanH3 := by
  have hBridge1 : q11EdgeS004G014082F04AtanDown = N3.frac (117722136005) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (117722136005 : Int) * (117722136005 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13858501305579717360025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G014082F04AtanDown * q11EdgeS004G014082F04AtanDown) = N3.frac (13858501305579717360025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F04AtanDown ^ 2) = (q11EdgeS004G014082F04AtanDown * q11EdgeS004G014082F04AtanDown) := pow_two q11EdgeS004G014082F04AtanDown
  have hBridge8 : (q11EdgeS004G014082F04AtanDown ^ 2) = N3.frac (13858501305579717360025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082F04AtanDown ^ 2)) = N3.frac (-13858501305579717360025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13858501305579717360025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082F04AtanH3 = N3.frac (143410711449631070091141525525025227058436513685199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_06e6f0d76b0bec35
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082F04AtanH4 = N3.frac (13173457504010703465527711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4c9cc3901c89bd90
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-13858501305579717360025 : Int) * (13173457504010703465527711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-182564378018331258717610416269541698214401152775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082F04AtanDown ^ 2)) * q11EdgeS004G014082F04AtanH4) = N3.frac (-182564378018331258717610416269541698214401152775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-182564378018331258717610416269541698214401152775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143410711449631070091141525525025227058436513685199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G014082F04AtanDown ^ 2)) * q11EdgeS004G014082F04AtanH4)) = N3.frac (143410711449631070091141525525025227058436513685199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143410711449631070091141525525025227058436513685199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143410711449631070091141525525025227058436513685199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G014082F04AtanDown ^ 2)) * q11EdgeS004G014082F04AtanH4)) = q11EdgeS004G014082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082F04AtanDown ^ 2) 3 2 q11EdgeS004G014082F04AtanH4 q11EdgeS004G014082F04AtanH3 q11EdgeS004G014082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f509cdbb078663a3 : q11EdgeS004G014082F04AtanH2 = N3.frac (1214487728232126198872887575689134005365129927970464819414261380754801654893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G014082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F04AtanH2_exact : hsum (-q11EdgeS004G014082F04AtanDown ^ 2) 2 4 = q11EdgeS004G014082F04AtanH2 := by
  have hBridge1 : q11EdgeS004G014082F04AtanDown = N3.frac (117722136005) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (117722136005 : Int) * (117722136005 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13858501305579717360025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G014082F04AtanDown * q11EdgeS004G014082F04AtanDown) = N3.frac (13858501305579717360025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F04AtanDown ^ 2) = (q11EdgeS004G014082F04AtanDown * q11EdgeS004G014082F04AtanDown) := pow_two q11EdgeS004G014082F04AtanDown
  have hBridge8 : (q11EdgeS004G014082F04AtanDown ^ 2) = N3.frac (13858501305579717360025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082F04AtanDown ^ 2)) = N3.frac (-13858501305579717360025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13858501305579717360025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082F04AtanH2 = N3.frac (1214487728232126198872887575689134005365129927970464819414261380754801654893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f509cdbb078663a3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082F04AtanH3 = N3.frac (143410711449631070091141525525025227058436513685199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_06e6f0d76b0bec35
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-13858501305579717360025 : Int) * (143410711449631070091141525525025227058436513685199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1987457531858828305667518465141705220663282512867823712802343348196769975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082F04AtanDown ^ 2)) * q11EdgeS004G014082F04AtanH3) = N3.frac (-1987457531858828305667518465141705220663282512867823712802343348196769975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1987457531858828305667518465141705220663282512867823712802343348196769975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1214487728232126198872887575689134005365129927970464819414261380754801654893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G014082F04AtanDown ^ 2)) * q11EdgeS004G014082F04AtanH3)) = N3.frac (1214487728232126198872887575689134005365129927970464819414261380754801654893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1214487728232126198872887575689134005365129927970464819414261380754801654893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1214487728232126198872887575689134005365129927970464819414261380754801654893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G014082F04AtanDown ^ 2)) * q11EdgeS004G014082F04AtanH3)) = q11EdgeS004G014082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082F04AtanDown ^ 2) 2 3 q11EdgeS004G014082F04AtanH3 q11EdgeS004G014082F04AtanH2 q11EdgeS004G014082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_434236c8f6557551 : q11EdgeS004G014082F04AtanH1 = N3.frac (490046809344267135855330396153724662792504813215598395855897954016515857736560510036787827865578591) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G014082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F04AtanH1_exact : hsum (-q11EdgeS004G014082F04AtanDown ^ 2) 1 5 = q11EdgeS004G014082F04AtanH1 := by
  have hBridge1 : q11EdgeS004G014082F04AtanDown = N3.frac (117722136005) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (117722136005 : Int) * (117722136005 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13858501305579717360025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G014082F04AtanDown * q11EdgeS004G014082F04AtanDown) = N3.frac (13858501305579717360025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F04AtanDown ^ 2) = (q11EdgeS004G014082F04AtanDown * q11EdgeS004G014082F04AtanDown) := pow_two q11EdgeS004G014082F04AtanDown
  have hBridge8 : (q11EdgeS004G014082F04AtanDown ^ 2) = N3.frac (13858501305579717360025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082F04AtanDown ^ 2)) = N3.frac (-13858501305579717360025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13858501305579717360025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082F04AtanH1 = N3.frac (490046809344267135855330396153724662792504813215598395855897954016515857736560510036787827865578591) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_434236c8f6557551
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082F04AtanH2 = N3.frac (1214487728232126198872887575689134005365129927970464819414261380754801654893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f509cdbb078663a3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-13858501305579717360025 : Int) * (1214487728232126198872887575689134005365129927970464819414261380754801654893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-3366195953463093177919617971441875680719931448788394001868657390416898918767457018516414216770465 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082F04AtanDown ^ 2)) * q11EdgeS004G014082F04AtanH2) = N3.frac (-3366195953463093177919617971441875680719931448788394001868657390416898918767457018516414216770465) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-3366195953463093177919617971441875680719931448788394001868657390416898918767457018516414216770465 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (490046809344267135855330396153724662792504813215598395855897954016515857736560510036787827865578591 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G014082F04AtanDown ^ 2)) * q11EdgeS004G014082F04AtanH2)) = N3.frac (490046809344267135855330396153724662792504813215598395855897954016515857736560510036787827865578591) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (490046809344267135855330396153724662792504813215598395855897954016515857736560510036787827865578591 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (490046809344267135855330396153724662792504813215598395855897954016515857736560510036787827865578591 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G014082F04AtanDown ^ 2)) * q11EdgeS004G014082F04AtanH2)) = q11EdgeS004G014082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082F04AtanDown ^ 2) 1 4 q11EdgeS004G014082F04AtanH2 q11EdgeS004G014082F04AtanH1 q11EdgeS004G014082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4d5de71e66fc138d : q11EdgeS004G014082F04AtanH0 = N3.frac (1782707851167134951692430544566418248532983126856899938541647613261787880989447376285492352781850086761926049570770333684793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G014082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F04AtanH0_exact : hsum (-q11EdgeS004G014082F04AtanDown ^ 2) 0 6 = q11EdgeS004G014082F04AtanH0 := by
  have hBridge1 : q11EdgeS004G014082F04AtanDown = N3.frac (117722136005) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (117722136005 : Int) * (117722136005 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13858501305579717360025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G014082F04AtanDown * q11EdgeS004G014082F04AtanDown) = N3.frac (13858501305579717360025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F04AtanDown ^ 2) = (q11EdgeS004G014082F04AtanDown * q11EdgeS004G014082F04AtanDown) := pow_two q11EdgeS004G014082F04AtanDown
  have hBridge8 : (q11EdgeS004G014082F04AtanDown ^ 2) = N3.frac (13858501305579717360025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082F04AtanDown ^ 2)) = N3.frac (-13858501305579717360025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13858501305579717360025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082F04AtanH0 = N3.frac (1782707851167134951692430544566418248532983126856899938541647613261787880989447376285492352781850086761926049570770333684793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4d5de71e66fc138d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082F04AtanH1 = N3.frac (490046809344267135855330396153724662792504813215598395855897954016515857736560510036787827865578591) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_434236c8f6557551
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-13858501305579717360025 : Int) * (490046809344267135855330396153724662792504813215598395855897954016515857736560510036787827865578591 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-6791314347092700939121441631668980377502987573751955849999320820880921068223571592851877041285430423154848606343679224775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082F04AtanDown ^ 2)) * q11EdgeS004G014082F04AtanH1) = N3.frac (-6791314347092700939121441631668980377502987573751955849999320820880921068223571592851877041285430423154848606343679224775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-6791314347092700939121441631668980377502987573751955849999320820880921068223571592851877041285430423154848606343679224775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1782707851167134951692430544566418248532983126856899938541647613261787880989447376285492352781850086761926049570770333684793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G014082F04AtanDown ^ 2)) * q11EdgeS004G014082F04AtanH1)) = N3.frac (1782707851167134951692430544566418248532983126856899938541647613261787880989447376285492352781850086761926049570770333684793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1782707851167134951692430544566418248532983126856899938541647613261787880989447376285492352781850086761926049570770333684793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1782707851167134951692430544566418248532983126856899938541647613261787880989447376285492352781850086761926049570770333684793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G014082F04AtanDown ^ 2)) * q11EdgeS004G014082F04AtanH1)) = q11EdgeS004G014082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082F04AtanDown ^ 2) 0 5 q11EdgeS004G014082F04AtanH1 q11EdgeS004G014082F04AtanH0 q11EdgeS004G014082F04AtanH1_exact hBridge33
theorem q11EdgeS004G014082F04AtanP0_exact : (q11EdgeS004G014082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G014082F04AtanP0 := by
  have hBridge1 : q11EdgeS004G014082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G014082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_58cb3fbf1753db65 : q11EdgeS004G014082F04AtanP1 = N3.frac (13858501305579717360025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G014082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F04AtanP1_exact : (q11EdgeS004G014082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G014082F04AtanP1 := by
  have hBridge1 : q11EdgeS004G014082F04AtanP1 = N3.frac (13858501305579717360025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_58cb3fbf1753db65
  have hBridge2 : q11EdgeS004G014082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G014082F04AtanDown = N3.frac (117722136005) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (117722136005 : Int) * (117722136005 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13858501305579717360025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G014082F04AtanDown * q11EdgeS004G014082F04AtanDown) = N3.frac (13858501305579717360025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082F04AtanDown ^ 2) = (q11EdgeS004G014082F04AtanDown * q11EdgeS004G014082F04AtanDown) := pow_two q11EdgeS004G014082F04AtanDown
  have hBridge10 : (q11EdgeS004G014082F04AtanDown ^ 2) = N3.frac (13858501305579717360025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (13858501305579717360025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13858501305579717360025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082F04AtanP0 * (q11EdgeS004G014082F04AtanDown ^ 2)) = N3.frac (13858501305579717360025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13858501305579717360025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (13858501305579717360025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082F04AtanP0 * (q11EdgeS004G014082F04AtanDown ^ 2)) = q11EdgeS004G014082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082F04AtanDown ^ 2) 0 q11EdgeS004G014082F04AtanP0 q11EdgeS004G014082F04AtanP1 q11EdgeS004G014082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a7704a68b6ba38f0 : q11EdgeS004G014082F04AtanP2 = N3.frac (192058058436754730606211306882764355468000625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G014082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F04AtanP2_exact : (q11EdgeS004G014082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G014082F04AtanP2 := by
  have hBridge1 : q11EdgeS004G014082F04AtanP2 = N3.frac (192058058436754730606211306882764355468000625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a7704a68b6ba38f0
  have hBridge2 : q11EdgeS004G014082F04AtanP1 = N3.frac (13858501305579717360025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_58cb3fbf1753db65
  have hBridge3 : q11EdgeS004G014082F04AtanDown = N3.frac (117722136005) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (117722136005 : Int) * (117722136005 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13858501305579717360025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G014082F04AtanDown * q11EdgeS004G014082F04AtanDown) = N3.frac (13858501305579717360025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082F04AtanDown ^ 2) = (q11EdgeS004G014082F04AtanDown * q11EdgeS004G014082F04AtanDown) := pow_two q11EdgeS004G014082F04AtanDown
  have hBridge10 : (q11EdgeS004G014082F04AtanDown ^ 2) = N3.frac (13858501305579717360025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13858501305579717360025 : Int) * (13858501305579717360025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (192058058436754730606211306882764355468000625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082F04AtanP1 * (q11EdgeS004G014082F04AtanDown ^ 2)) = N3.frac (192058058436754730606211306882764355468000625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (192058058436754730606211306882764355468000625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (192058058436754730606211306882764355468000625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082F04AtanP1 * (q11EdgeS004G014082F04AtanDown ^ 2)) = q11EdgeS004G014082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082F04AtanDown ^ 2) 1 q11EdgeS004G014082F04AtanP1 q11EdgeS004G014082F04AtanP2 q11EdgeS004G014082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1a8cbca68ffa5c0e : q11EdgeS004G014082F04AtanP3 = N3.frac (2661636853592871084679585468396008188954151811629395620690050015625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G014082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F04AtanP3_exact : (q11EdgeS004G014082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G014082F04AtanP3 := by
  have hBridge1 : q11EdgeS004G014082F04AtanP3 = N3.frac (2661636853592871084679585468396008188954151811629395620690050015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1a8cbca68ffa5c0e
  have hBridge2 : q11EdgeS004G014082F04AtanP2 = N3.frac (192058058436754730606211306882764355468000625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a7704a68b6ba38f0
  have hBridge3 : q11EdgeS004G014082F04AtanDown = N3.frac (117722136005) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (117722136005 : Int) * (117722136005 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13858501305579717360025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G014082F04AtanDown * q11EdgeS004G014082F04AtanDown) = N3.frac (13858501305579717360025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082F04AtanDown ^ 2) = (q11EdgeS004G014082F04AtanDown * q11EdgeS004G014082F04AtanDown) := pow_two q11EdgeS004G014082F04AtanDown
  have hBridge10 : (q11EdgeS004G014082F04AtanDown ^ 2) = N3.frac (13858501305579717360025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (192058058436754730606211306882764355468000625 : Int) * (13858501305579717360025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2661636853592871084679585468396008188954151811629395620690050015625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082F04AtanP2 * (q11EdgeS004G014082F04AtanDown ^ 2)) = N3.frac (2661636853592871084679585468396008188954151811629395620690050015625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2661636853592871084679585468396008188954151811629395620690050015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2661636853592871084679585468396008188954151811629395620690050015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082F04AtanP2 * (q11EdgeS004G014082F04AtanDown ^ 2)) = q11EdgeS004G014082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082F04AtanDown ^ 2) 2 q11EdgeS004G014082F04AtanP2 q11EdgeS004G014082F04AtanP3 q11EdgeS004G014082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f944817f11943450 : q11EdgeS004G014082F04AtanP4 = N3.frac (36886297810495894955838907381995723254161686405182875639695207464967064954468335000390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G014082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F04AtanP4_exact : (q11EdgeS004G014082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G014082F04AtanP4 := by
  have hBridge1 : q11EdgeS004G014082F04AtanP4 = N3.frac (36886297810495894955838907381995723254161686405182875639695207464967064954468335000390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f944817f11943450
  have hBridge2 : q11EdgeS004G014082F04AtanP3 = N3.frac (2661636853592871084679585468396008188954151811629395620690050015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1a8cbca68ffa5c0e
  have hBridge3 : q11EdgeS004G014082F04AtanDown = N3.frac (117722136005) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (117722136005 : Int) * (117722136005 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13858501305579717360025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G014082F04AtanDown * q11EdgeS004G014082F04AtanDown) = N3.frac (13858501305579717360025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082F04AtanDown ^ 2) = (q11EdgeS004G014082F04AtanDown * q11EdgeS004G014082F04AtanDown) := pow_two q11EdgeS004G014082F04AtanDown
  have hBridge10 : (q11EdgeS004G014082F04AtanDown ^ 2) = N3.frac (13858501305579717360025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2661636853592871084679585468396008188954151811629395620690050015625 : Int) * (13858501305579717360025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (36886297810495894955838907381995723254161686405182875639695207464967064954468335000390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082F04AtanP3 * (q11EdgeS004G014082F04AtanDown ^ 2)) = N3.frac (36886297810495894955838907381995723254161686405182875639695207464967064954468335000390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36886297810495894955838907381995723254161686405182875639695207464967064954468335000390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (36886297810495894955838907381995723254161686405182875639695207464967064954468335000390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082F04AtanP3 * (q11EdgeS004G014082F04AtanDown ^ 2)) = q11EdgeS004G014082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082F04AtanDown ^ 2) 3 q11EdgeS004G014082F04AtanP3 q11EdgeS004G014082F04AtanP4 q11EdgeS004G014082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1eb512f317d1c613 : q11EdgeS004G014082F04AtanP5 = N3.frac (511188806364759630130433033283060509568889622627970755753683291598673800220754565753067732066149385468759765625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G014082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F04AtanP5_exact : (q11EdgeS004G014082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G014082F04AtanP5 := by
  have hBridge1 : q11EdgeS004G014082F04AtanP5 = N3.frac (511188806364759630130433033283060509568889622627970755753683291598673800220754565753067732066149385468759765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1eb512f317d1c613
  have hBridge2 : q11EdgeS004G014082F04AtanP4 = N3.frac (36886297810495894955838907381995723254161686405182875639695207464967064954468335000390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f944817f11943450
  have hBridge3 : q11EdgeS004G014082F04AtanDown = N3.frac (117722136005) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (117722136005 : Int) * (117722136005 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13858501305579717360025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G014082F04AtanDown * q11EdgeS004G014082F04AtanDown) = N3.frac (13858501305579717360025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082F04AtanDown ^ 2) = (q11EdgeS004G014082F04AtanDown * q11EdgeS004G014082F04AtanDown) := pow_two q11EdgeS004G014082F04AtanDown
  have hBridge10 : (q11EdgeS004G014082F04AtanDown ^ 2) = N3.frac (13858501305579717360025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36886297810495894955838907381995723254161686405182875639695207464967064954468335000390625 : Int) * (13858501305579717360025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (511188806364759630130433033283060509568889622627970755753683291598673800220754565753067732066149385468759765625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082F04AtanP4 * (q11EdgeS004G014082F04AtanDown ^ 2)) = N3.frac (511188806364759630130433033283060509568889622627970755753683291598673800220754565753067732066149385468759765625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (511188806364759630130433033283060509568889622627970755753683291598673800220754565753067732066149385468759765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (511188806364759630130433033283060509568889622627970755753683291598673800220754565753067732066149385468759765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082F04AtanP4 * (q11EdgeS004G014082F04AtanDown ^ 2)) = q11EdgeS004G014082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082F04AtanDown ^ 2) 4 q11EdgeS004G014082F04AtanP4 q11EdgeS004G014082F04AtanP5 q11EdgeS004G014082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4c1bde3a704f179a : q11EdgeS004G014082F04AtanP6 = N3.frac (7084310740403758665474032881941312590719330619750298191014761864425345753604171874828707571663955306522157409056782149064062744140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G014082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F04AtanP6_exact : (q11EdgeS004G014082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G014082F04AtanP6 := by
  have hBridge1 : q11EdgeS004G014082F04AtanP6 = N3.frac (7084310740403758665474032881941312590719330619750298191014761864425345753604171874828707571663955306522157409056782149064062744140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4c1bde3a704f179a
  have hBridge2 : q11EdgeS004G014082F04AtanP5 = N3.frac (511188806364759630130433033283060509568889622627970755753683291598673800220754565753067732066149385468759765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1eb512f317d1c613
  have hBridge3 : q11EdgeS004G014082F04AtanDown = N3.frac (117722136005) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (117722136005 : Int) * (117722136005 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13858501305579717360025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G014082F04AtanDown * q11EdgeS004G014082F04AtanDown) = N3.frac (13858501305579717360025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082F04AtanDown ^ 2) = (q11EdgeS004G014082F04AtanDown * q11EdgeS004G014082F04AtanDown) := pow_two q11EdgeS004G014082F04AtanDown
  have hBridge10 : (q11EdgeS004G014082F04AtanDown ^ 2) = N3.frac (13858501305579717360025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (511188806364759630130433033283060509568889622627970755753683291598673800220754565753067732066149385468759765625 : Int) * (13858501305579717360025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (7084310740403758665474032881941312590719330619750298191014761864425345753604171874828707571663955306522157409056782149064062744140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082F04AtanP5 * (q11EdgeS004G014082F04AtanDown ^ 2)) = N3.frac (7084310740403758665474032881941312590719330619750298191014761864425345753604171874828707571663955306522157409056782149064062744140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7084310740403758665474032881941312590719330619750298191014761864425345753604171874828707571663955306522157409056782149064062744140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (7084310740403758665474032881941312590719330619750298191014761864425345753604171874828707571663955306522157409056782149064062744140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082F04AtanP5 * (q11EdgeS004G014082F04AtanDown ^ 2)) = q11EdgeS004G014082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082F04AtanDown ^ 2) 5 q11EdgeS004G014082F04AtanP5 q11EdgeS004G014082F04AtanP6 q11EdgeS004G014082F04AtanP5_exact hBridge19
def q11EdgeS004G014082F04AtanSeries : QI := ⟨((3298232874485133288681900087114971169586216349490560739574353609192200144415175310477321236556386695227308921673141151985104395369634070565145447970902872760295 : Rat) / (9009 * 2 ^ 520)), ((3298232874514413017918478983154842941145282084649646631838463450772586065601961147614977771231022730504886020080340423836561378920009970606103632709137885487129 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS004G014082F04AtanShifted : QI := ⟨((3298232874485133288681900087114971169586216349490560739574353609192200144415175310477321236556386695227308921673141151985104395369634070565145447970902872760295 : Rat) / (9009 * 2 ^ 520)), ((3298232874514413017918478983154842941145282084649646631838463450772586065601961147614977771231022730504886020080340423836561378920009970606103632709137885487129 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS004G014082F04AtanPositive : QI := ⟨((4317730597496984008766955577918084446296805553431827641762639525525431284382895879035612622184723990291605115787001532441333736490230380319699750604949798760725849760638186807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4317730597499776341358126012997674617048829783998462446583659718446866022281710332198489030859222523894463415797110182845876005216931213417739307557708457249676836484746562249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS004G014082F04AtanValue : QI := ⟨((804916728267 : Rat) / 549755813888), ((201229182067 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_5ffecd41cb6a85e8 : q11EdgeS004G014082F04AtanSeries.lo = N3.frac (3298232874485133288681900087114971169586216349490560739574353609192200144415175310477321236556386695227308921673141151985104395369634070565145447970902872760295) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G014082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_30bdfe8ebed4a789 : q11EdgeS004G014082F04AtanSeries.hi = N3.frac (3298232874514413017918478983154842941145282084649646631838463450772586065601961147614977771231022730504886020080340423836561378920009970606103632709137885487129) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G014082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F04AtanSeries_exact : atser q11EdgeS004G014082F04AtanRatio = q11EdgeS004G014082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G014082F04AtanRatio q11EdgeS004G014082F04AtanDown q11EdgeS004G014082F04AtanUp q11EdgeS004G014082F04AtanH0 q11EdgeS004G014082F04AtanP6 q11EdgeS004G014082F04AtanSeries
    q11EdgeS004G014082F04AtanDown_exact q11EdgeS004G014082F04AtanUp_exact q11EdgeS004G014082F04AtanH0_exact q11EdgeS004G014082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082F04AtanDown = N3.frac (117722136005) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G014082F04AtanUp = N3.frac (58861068003) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G014082F04AtanH0 = N3.frac (1782707851167134951692430544566418248532983126856899938541647613261787880989447376285492352781850086761926049570770333684793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4d5de71e66fc138d
  have hBridge7 : q11EdgeS004G014082F04AtanP6 = N3.frac (7084310740403758665474032881941312590719330619750298191014761864425345753604171874828707571663955306522157409056782149064062744140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4c1bde3a704f179a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (117722136005 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 117722136005 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G014082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (117722136005 : Int) * (1782707851167134951692430544566418248532983126856899938541647613261787880989447376285492352781850086761926049570770333684793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (209864176112278758769325413496464102809513731388218142737675981685187834595300478000871142462572396009308508463322597094660434346271965 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G014082F04AtanDown * q11EdgeS004G014082F04AtanH0) = N3.frac (209864176112278758769325413496464102809513731388218142737675981685187834595300478000871142462572396009308508463322597094660434346271965) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (117722136005 : Int) * (7084310740403758665474032881941312590719330619750298191014761864425345753604171874828707571663955306522157409056782149064062744140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (833980192483493526230131396723737309232879940000805542781945265166567923974939540383980948829797430750642878055000926919775777823576173095703125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G014082F04AtanDown * q11EdgeS004G014082F04AtanP6) = N3.frac (833980192483493526230131396723737309232879940000805542781945265166567923974939540383980948829797430750642878055000926919775777823576173095703125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (833980192483493526230131396723737309232879940000805542781945265166567923974939540383980948829797430750642878055000926919775777823576173095703125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (833980192483493526230131396723737309232879940000805542781945265166567923974939540383980948829797430750642878055000926919775777823576173095703125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G014082F04AtanDown * q11EdgeS004G014082F04AtanP6) / (13 : Rat)) = N3.frac (833980192483493526230131396723737309232879940000805542781945265166567923974939540383980948829797430750642878055000926919775777823576173095703125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((209864176112278758769325413496464102809513731388218142737675981685187834595300478000871142462572396009308508463322597094660434346271965 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (833980192483493526230131396723737309232879940000805542781945265166567923974939540383980948829797430750642878055000926919775777823576173095703125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3298232874485133288681900087114971169586216349490560739574353609192200144415175310477321236556386695227308921673141151985104395369634070565145447970902872760295 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G014082F04AtanDown * q11EdgeS004G014082F04AtanH0) - ((q11EdgeS004G014082F04AtanDown * q11EdgeS004G014082F04AtanP6) / (13 : Rat))) = N3.frac (3298232874485133288681900087114971169586216349490560739574353609192200144415175310477321236556386695227308921673141151985104395369634070565145447970902872760295) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((209864176112278758769325413496464102809513731388218142737675981685187834595300478000871142462572396009308508463322597094660434346271965 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (833980192483493526230131396723737309232879940000805542781945265166567923974939540383980948829797430750642878055000926919775777823576173095703125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3298232874486289185228682209142326131702075449401157511171194725674495920552696173619950502759358892822387020912161543014088626654344879793208924546813517291545 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G014082F04AtanDown * q11EdgeS004G014082F04AtanH0) + ((q11EdgeS004G014082F04AtanDown * q11EdgeS004G014082F04AtanP6) / (13 : Rat))) = N3.frac (3298232874486289185228682209142326131702075449401157511171194725674495920552696173619950502759358892822387020912161543014088626654344879793208924546813517291545) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((58861068003 : Int) * 1099511627776 - (117722136005 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G014082F04AtanUp - q11EdgeS004G014082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((3298232874486289185228682209142326131702075449401157511171194725674495920552696173619950502759358892822387020912161543014088626654344879793208924546813517291545 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3298232874514413017918478983154842941145282084649646631838463450772586065601961147614977771231022730504886020080340423836561378920009970606103632709137885487129 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G014082F04AtanDown * q11EdgeS004G014082F04AtanH0) + ((q11EdgeS004G014082F04AtanDown * q11EdgeS004G014082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G014082F04AtanUp - q11EdgeS004G014082F04AtanDown)) = N3.frac (3298232874514413017918478983154842941145282084649646631838463450772586065601961147614977771231022730504886020080340423836561378920009970606103632709137885487129) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G014082F04AtanSeries.lo = N3.frac (3298232874485133288681900087114971169586216349490560739574353609192200144415175310477321236556386695227308921673141151985104395369634070565145447970902872760295) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5ffecd41cb6a85e8
  have hBridge52 : q11EdgeS004G014082F04AtanSeries.hi = N3.frac (3298232874514413017918478983154842941145282084649646631838463450772586065601961147614977771231022730504886020080340423836561378920009970606103632709137885487129) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_30bdfe8ebed4a789
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (3298232874485133288681900087114971169586216349490560739574353609192200144415175310477321236556386695227308921673141151985104395369634070565145447970902872760295 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3298232874485133288681900087114971169586216349490560739574353609192200144415175310477321236556386695227308921673141151985104395369634070565145447970902872760295 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G014082F04AtanDown * q11EdgeS004G014082F04AtanH0) - ((q11EdgeS004G014082F04AtanDown * q11EdgeS004G014082F04AtanP6) / (13 : Rat))) = q11EdgeS004G014082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (3298232874514413017918478983154842941145282084649646631838463450772586065601961147614977771231022730504886020080340423836561378920009970606103632709137885487129 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3298232874514413017918478983154842941145282084649646631838463450772586065601961147614977771231022730504886020080340423836561378920009970606103632709137885487129 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G014082F04AtanDown * q11EdgeS004G014082F04AtanH0) + ((q11EdgeS004G014082F04AtanDown * q11EdgeS004G014082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G014082F04AtanUp - q11EdgeS004G014082F04AtanDown)) = q11EdgeS004G014082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_368fb2bb58478c68 : q11EdgeS004G014082F04AtanShifted.lo = N3.frac (3298232874485133288681900087114971169586216349490560739574353609192200144415175310477321236556386695227308921673141151985104395369634070565145447970902872760295) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G014082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_33a222fc3934db9b : q11EdgeS004G014082F04AtanShifted.hi = N3.frac (3298232874514413017918478983154842941145282084649646631838463450772586065601961147614977771231022730504886020080340423836561378920009970606103632709137885487129) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G014082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F04AtanShifted_exact : atanS q11EdgeS004G014082F04AtanReduced = q11EdgeS004G014082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G014082F04AtanReduced q11EdgeS004G014082F04AtanRatio q11EdgeS004G014082F04AtanIndex q11EdgeS004G014082F04AtanSeries q11EdgeS004G014082F04AtanShifted
    q11EdgeS004G014082F04AtanIndex_exact q11EdgeS004G014082F04AtanRatio_exact q11EdgeS004G014082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082F04AtanSeries.lo = N3.frac (3298232874485133288681900087114971169586216349490560739574353609192200144415175310477321236556386695227308921673141151985104395369634070565145447970902872760295) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5ffecd41cb6a85e8
  have hBridge5 : q11EdgeS004G014082F04AtanSeries.hi = N3.frac (3298232874514413017918478983154842941145282084649646631838463450772586065601961147614977771231022730504886020080340423836561378920009970606103632709137885487129) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_30bdfe8ebed4a789
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (3298232874485133288681900087114971169586216349490560739574353609192200144415175310477321236556386695227308921673141151985104395369634070565145447970902872760295 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3298232874485133288681900087114971169586216349490560739574353609192200144415175310477321236556386695227308921673141151985104395369634070565145447970902872760295 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS004G014082F04AtanSeries.lo) = N3.frac (3298232874485133288681900087114971169586216349490560739574353609192200144415175310477321236556386695227308921673141151985104395369634070565145447970902872760295) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (3298232874514413017918478983154842941145282084649646631838463450772586065601961147614977771231022730504886020080340423836561378920009970606103632709137885487129 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3298232874514413017918478983154842941145282084649646631838463450772586065601961147614977771231022730504886020080340423836561378920009970606103632709137885487129 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS004G014082F04AtanSeries.hi) = N3.frac (3298232874514413017918478983154842941145282084649646631838463450772586065601961147614977771231022730504886020080340423836561378920009970606103632709137885487129) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS004G014082F04AtanShifted.lo = N3.frac (3298232874485133288681900087114971169586216349490560739574353609192200144415175310477321236556386695227308921673141151985104395369634070565145447970902872760295) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_368fb2bb58478c68
  have hBridge17 : q11EdgeS004G014082F04AtanShifted.hi = N3.frac (3298232874514413017918478983154842941145282084649646631838463450772586065601961147614977771231022730504886020080340423836561378920009970606103632709137885487129) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_33a222fc3934db9b
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (3298232874485133288681900087114971169586216349490560739574353609192200144415175310477321236556386695227308921673141151985104395369634070565145447970902872760295 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3298232874485133288681900087114971169586216349490560739574353609192200144415175310477321236556386695227308921673141151985104395369634070565145447970902872760295 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS004G014082F04AtanSeries.lo) = q11EdgeS004G014082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (3298232874514413017918478983154842941145282084649646631838463450772586065601961147614977771231022730504886020080340423836561378920009970606103632709137885487129 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3298232874514413017918478983154842941145282084649646631838463450772586065601961147614977771231022730504886020080340423836561378920009970606103632709137885487129 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS004G014082F04AtanSeries.hi) = q11EdgeS004G014082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS004G014082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_28408f8fdbcf3ff1 : q11EdgeS004G014082F04AtanPositive.lo = N3.frac (4317730597496984008766955577918084446296805553431827641762639525525431284382895879035612622184723990291605115787001532441333736490230380319699750604949798760725849760638186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G014082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_10617f89c835cdd3 : q11EdgeS004G014082F04AtanPositive.hi = N3.frac (4317730597499776341358126012997674617048829783998462446583659718446866022281710332198489030859222523894463415797110182845876005216931213417739307557708457249676836484746562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G014082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F04AtanPositive_exact : atanP q11EdgeS004G014082F04AtanMagnitude = q11EdgeS004G014082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G014082F04AtanMagnitude q11EdgeS004G014082F04AtanReduced q11EdgeS004G014082F04AtanShifted q11EdgeS004G014082F04AtanPositive
    q11EdgeS004G014082F04AtanReduced_exact q11EdgeS004G014082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082F04AtanMagnitude = N3.frac (37157682241365141499541) (3978386050650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3978386050650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3978386050649999999999 rfl
  have hInt7 : (1 : Int) * 3978386050650000000000 < (37157682241365141499541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33179296190715141499540 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G014082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G014082F04AtanShifted.lo = N3.frac (3298232874485133288681900087114971169586216349490560739574353609192200144415175310477321236556386695227308921673141151985104395369634070565145447970902872760295) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_368fb2bb58478c68
  have hBridge24 : q11EdgeS004G014082F04AtanShifted.hi = N3.frac (3298232874514413017918478983154842941145282084649646631838463450772586065601961147614977771231022730504886020080340423836561378920009970606103632709137885487129) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_33a222fc3934db9b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (3298232874514413017918478983154842941145282084649646631838463450772586065601961147614977771231022730504886020080340423836561378920009970606103632709137885487129 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4317730597496984008766955577918084446296805553431827641762639525525431284382895879035612622184723990291605115787001532441333736490230380319699750604949798760725849760638186807 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G014082F04AtanShifted.hi) = N3.frac (4317730597496984008766955577918084446296805553431827641762639525525431284382895879035612622184723990291605115787001532441333736490230380319699750604949798760725849760638186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (3298232874485133288681900087114971169586216349490560739574353609192200144415175310477321236556386695227308921673141151985104395369634070565145447970902872760295 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4317730597499776341358126012997674617048829783998462446583659718446866022281710332198489030859222523894463415797110182845876005216931213417739307557708457249676836484746562249 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G014082F04AtanShifted.lo) = N3.frac (4317730597499776341358126012997674617048829783998462446583659718446866022281710332198489030859222523894463415797110182845876005216931213417739307557708457249676836484746562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G014082F04AtanPositive.lo = N3.frac (4317730597496984008766955577918084446296805553431827641762639525525431284382895879035612622184723990291605115787001532441333736490230380319699750604949798760725849760638186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_28408f8fdbcf3ff1
  have hBridge46 : q11EdgeS004G014082F04AtanPositive.hi = N3.frac (4317730597499776341358126012997674617048829783998462446583659718446866022281710332198489030859222523894463415797110182845876005216931213417739307557708457249676836484746562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_10617f89c835cdd3
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4317730597496984008766955577918084446296805553431827641762639525525431284382895879035612622184723990291605115787001532441333736490230380319699750604949798760725849760638186807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4317730597496984008766955577918084446296805553431827641762639525525431284382895879035612622184723990291605115787001532441333736490230380319699750604949798760725849760638186807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G014082F04AtanShifted.hi) = q11EdgeS004G014082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4317730597499776341358126012997674617048829783998462446583659718446866022281710332198489030859222523894463415797110182845876005216931213417739307557708457249676836484746562249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4317730597499776341358126012997674617048829783998462446583659718446866022281710332198489030859222523894463415797110182845876005216931213417739307557708457249676836484746562249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G014082F04AtanShifted.lo) = q11EdgeS004G014082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G014082F04AtanValue_exact : atanI q11EdgeS004G014082F04AtanArgument = q11EdgeS004G014082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G014082F04AtanArgument q11EdgeS004G014082F04AtanMagnitude q11EdgeS004G014082F04AtanPositive q11EdgeS004G014082F04AtanValue
    q11EdgeS004G014082F04AtanMagnitude_exact q11EdgeS004G014082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082F04AtanArgument = N3.frac (37157682241365141499541) (3978386050650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3978386050650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3978386050649999999999 rfl
  have hInt7 : (0 : Int) * 3978386050650000000000 ≤ (37157682241365141499541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37157682241365141499541 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G014082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G014082F04AtanPositive.lo = N3.frac (4317730597496984008766955577918084446296805553431827641762639525525431284382895879035612622184723990291605115787001532441333736490230380319699750604949798760725849760638186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_28408f8fdbcf3ff1
  have hBridge10 : q11EdgeS004G014082F04AtanPositive.hi = N3.frac (4317730597499776341358126012997674617048829783998462446583659718446866022281710332198489030859222523894463415797110182845876005216931213417739307557708457249676836484746562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_10617f89c835cdd3
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1609833456534 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4317730597496984008766955577918084446296805553431827641762639525525431284382895879035612622184723990291605115787001532441333736490230380319699750604949798760725849760638186807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1104332686181499559014152454504571215008788244869270690215812614945375385914720511937222649850391424270711803779654510025345711658662930276273577778236504000112748749737951232 rfl
  have hInt13 : (4317730597496984008766955577918084446296805553431827641762639525525431284382895879035612622184723990291605115787001532441333736490230380319699750604949798760725849760638186807 : Int) * 1099511627776 < ((1609833456534 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1844664912472134651680730143367412861223184574410926378629684578572431551266250794557115376326015630906522009950864357946858114763525220325470092727032334399887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS004G014082F04AtanPositive.lo) = N3.frac (1609833456534) 1099511627776 := root129_rdn_cert (1609833456534 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1609833456536 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4317730597499776341358126012997674617048829783998462446583659718446866022281710332198489030859222523894463415797110182845876005216931213417739307557708457249676836484746562249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1225537240137646347725590615160534936091384508885038281382576969904965826443300961449773845877747739480197450965926433943993759037245039240060836137547589305878453218101428223 rfl
  have hInt17 : (4317730597499776341358126012997674617048829783998462446583659718446866022281710332198489030859222523894463415797110182845876005216931213417739307557708457249676836484746562249 : Int) * 1099511627776 ≤ (1609833456536 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1723460358515987862969291982711449140140588310395158787462920223612841110737670345044564180298659315697036362764592434028210067384943111361682834367721249094121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS004G014082F04AtanPositive.hi) = N3.frac (1609833456536) 1099511627776 := root129_rup_cert (1609833456536 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G014082F04AtanValue.lo = N3.frac (804916728267) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G014082F04AtanValue.hi = N3.frac (201229182067) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1609833456534 : Int) * 549755813888 = (804916728267 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G014082F04AtanPositive.lo) = q11EdgeS004G014082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1609833456536 : Int) * 137438953472 = (201229182067 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G014082F04AtanPositive.hi) = q11EdgeS004G014082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G014082F04 : EV := ⟨⟨((3843070981071 : Rat) / 549755813888), ((3843070982647 : Rat) / 549755813888)⟩, ⟨((4172546712035 : Rat) / 2199023255552), ((4172546712985 : Rat) / 2199023255552)⟩, ⟨((804916728267 : Rat) / 549755813888), ((201229182067 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS004G014082F04AtU_exact : edge q11EdgeS004G014082F04U q11EdgeS004G014082Y = q11EdgeS004G014082F04 := by
  refine q11Edge082_exact q11EdgeS004G014082F04U q11EdgeS004G014082Y q11EdgeS004G014082F04LogArgument q11EdgeS004G014082F04AtanArgument q11EdgeS004G014082F04LogValue q11EdgeS004G014082F04AtanValue q11EdgeS004G014082F04
    q11EdgeS004G014082F04LogArgument_exact q11EdgeS004G014082F04AtanArgument_exact q11EdgeS004G014082F04LogValue_exact q11EdgeS004G014082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082F04U = N3.frac (37157682241365141499541) (5603632866192731045000) := rfl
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
  have hInt18 : (0 : Int) * 5603632866192731045000 ≤ (37157682241365141499541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37157682241365141499541 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G014082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1120726573238546209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1120726573238546208 rfl
  have hInt22 : (0 : Int) * 1120726573238546209 ≤ (795677210130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 795677210130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G014082F04LogValue.lo = N3.frac (4172546712035) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G014082F04LogValue.hi = N3.frac (4172546712985) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4172546712035 : Int) * (2199023255552 : Int) = (4172546712035 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F04LogValue.lo) = N3.frac (4172546712035) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4172546712985 : Int) * (2199023255552 : Int) = (4172546712985 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F04LogValue.hi) = N3.frac (4172546712985) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G014082F04AtanValue.lo = N3.frac (804916728267) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G014082F04AtanValue.hi = N3.frac (201229182067) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4172546712035 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1973523456483 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F04LogValue.lo) - (1 : Rat)) = N3.frac (1973523456483) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (12322518988333324222053839011840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (37157682241365141499541 : Int) * (1973523456483 : Int) * (12322518988333324222053839011840000 : Int) = (73331557491875920732682540077974303 : Int) * 5603632866192731045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G014082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F04LogValue.lo) - (1 : Rat))) = N3.frac (73331557491875920732682540077974303) (12322518988333324222053839011840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4813483979817704774239780864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (795677210130000000 : Int) * (804916728267 : Int) * (4813483979817704774239780864 : Int) = (5003546068237920857380546875 : Int) * 1120726573238546209 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G014082Y * q11EdgeS004G014082F04AtanValue.lo) = N3.frac (5003546068237920857380546875) (4813483979817704774239780864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (12322518988333324222053839011840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4813483979817704774239780864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (12322518988333324222053839011840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((73331557491875920732682540077974303 : Int) * 4813483979817704774239780864 + (5003546068237920857380546875 : Int) * 12322518988333324222053839011840000) * (12322518988333324222053839011840000 : Int) = (86140635426564998127576740077974303 : Int) * 12322518988333324222053839011840000 * 4813483979817704774239780864 := rfl
  have hBridge57 : ((q11EdgeS004G014082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082F04AtanValue.lo)) = N3.frac (86140635426564998127576740077974303) (12322518988333324222053839011840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4172546712985 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1973523457433 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F04LogValue.hi) - (1 : Rat)) = N3.frac (1973523457433) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (12322518988333324222053839011840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (37157682241365141499541 : Int) * (1973523457433 : Int) * (12322518988333324222053839011840000 : Int) = (73331557527175718861979424502538253 : Int) * 5603632866192731045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G014082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F04LogValue.hi) - (1 : Rat))) = N3.frac (73331557527175718861979424502538253) (12322518988333324222053839011840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1203370994954426193559945216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (795677210130000000 : Int) * (201229182067 : Int) * (1203370994954426193559945216 : Int) = (1250886517061034271396171875 : Int) * 1120726573238546209 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS004G014082Y * q11EdgeS004G014082F04AtanValue.hi) = N3.frac (1250886517061034271396171875) (1203370994954426193559945216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (12322518988333324222053839011840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1203370994954426193559945216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (12322518988333324222053839011840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((73331557527175718861979424502538253 : Int) * 1203370994954426193559945216 + (1250886517061034271396171875 : Int) * 12322518988333324222053839011840000) * (12322518988333324222053839011840000 : Int) = (86140635461880709801076224502538253 : Int) * 12322518988333324222053839011840000 * 1203370994954426193559945216 := rfl
  have hBridge77 : ((q11EdgeS004G014082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082F04AtanValue.hi)) = N3.frac (86140635461880709801076224502538253) (12322518988333324222053839011840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (12322518988333324222053839011840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7686141962142 : Int) * 12322518988333324222053839011840000 ≤ (86140635426564998127576740077974303 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1103761095943705861499086467760128 rfl
  have hInt80 : (86140635426564998127576740077974303 : Int) * 1099511627776 < ((7686141962142 : Int)+1) * 12322518988333324222053839011840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11218757892389618360554752544079871 rfl
  have hBridge81 : (rdn ((q11EdgeS004G014082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082F04AtanValue.lo))) = N3.frac (7686141962142) 1099511627776 := root129_rdn_cert (7686141962142 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (12322518988333324222053839011840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7686141965294 : Int)-1) * 12322518988333324222053839011840000 < (86140635461880709801076224502538253 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2882057054942244118919703668195327 rfl
  have hInt84 : (86140635461880709801076224502538253 : Int) * 1099511627776 ≤ (7686141965294 : Int) * 12322518988333324222053839011840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9440461933391080103134135343644672 rfl
  have hBridge85 : (rup ((q11EdgeS004G014082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082F04AtanValue.hi))) = N3.frac (7686141965294) 1099511627776 := root129_rup_cert (7686141965294 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G014082F04.g.lo = N3.frac (3843070981071) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7686141962142 : Int) * 549755813888 = (3843070981071 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G014082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082F04AtanValue.lo))) = q11EdgeS004G014082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G014082F04.g.hi = N3.frac (3843070982647) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7686141965294 : Int) * 549755813888 = (3843070982647 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G014082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082F04AtanValue.hi))) = q11EdgeS004G014082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G014082F04.l.lo = N3.frac (4172546712035) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4172546712035 : Int) * 2199023255552 = (4172546712035 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F04LogValue.lo) = q11EdgeS004G014082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G014082F04.l.hi = N3.frac (4172546712985) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4172546712985 : Int) * 2199023255552 = (4172546712985 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F04LogValue.hi) = q11EdgeS004G014082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G014082F04.a.lo = N3.frac (804916728267) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (804916728267 : Int) * 549755813888 = (804916728267 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G014082F04AtanValue.lo = q11EdgeS004G014082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G014082F04.a.hi = N3.frac (201229182067) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (201229182067 : Int) * 137438953472 = (201229182067 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS004G014082F04AtanValue.hi = q11EdgeS004G014082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G014082F04_exact : edge (q11EdgeS004G014082X + frequencyEdge 4) q11EdgeS004G014082Y = q11EdgeS004G014082F04 := by
  rw [q11EdgeS004G014082F04U_exact]
  exact q11EdgeS004G014082F04AtU_exact

end Li2Lean.P0.Q11Data
end
