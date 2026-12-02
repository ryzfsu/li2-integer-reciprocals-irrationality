/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G038.Coordinates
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
def q11EdgeS002G038082F04U : Rat := ((8678163977774451208309 : Rat) / 1260383001005667205000)
def q11EdgeS002G038082F04LogArgument : Rat := ((75378591894609359922557973443837270110639481 : Rat) / 1588565309224051698690396527212512025000000)
def q11EdgeS002G038082F04AtanArgument : Rat := ((8678163977774451208309 : Rat) / 260886698525000000000)
theorem q11EdgeS002G038082F04U_exact : q11EdgeS002G038082X + frequencyEdge 4 = q11EdgeS002G038082F04U := by
  have hBridge1 : q11EdgeS002G038082X = N3.frac (3006440473248948785809) (1260383001005667205000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006440473248948785809 : Int) * 2 + (9 : Int) * 1260383001005667205000) * (1260383001005667205000 : Int) = (8678163977774451208309 : Int) * 1260383001005667205000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G038082X + frequencyEdge 4) = N3.frac (8678163977774451208309) (1260383001005667205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G038082F04U = N3.frac (8678163977774451208309) (1260383001005667205000) := rfl
  have hInt9 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8678163977774451208309 : Int) * 1260383001005667205000 = (8678163977774451208309 : Int) * 1260383001005667205000 := rfl
  have hBridge12 : (q11EdgeS002G038082X + frequencyEdge 4) = q11EdgeS002G038082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G038082F04LogArgument_exact : q11EdgeS002G038082F04U ^ 2 + q11EdgeS002G038082Y ^ 2 = q11EdgeS002G038082F04LogArgument := by
  have hBridge1 : q11EdgeS002G038082F04U = N3.frac (8678163977774451208309) (1260383001005667205000) := rfl
  have hInt2 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8678163977774451208309 : Int) * (8678163977774451208309 : Int) * (1588565309224051698690396527212512025000000 : Int) = (75310530025142085685382348443837270110639481 : Int) * 1260383001005667205000 * 1260383001005667205000 := rfl
  have hBridge6 : (q11EdgeS002G038082F04U * q11EdgeS002G038082F04U) = N3.frac (75310530025142085685382348443837270110639481) (1588565309224051698690396527212512025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F04U ^ 2) = (q11EdgeS002G038082F04U * q11EdgeS002G038082F04U) := pow_two q11EdgeS002G038082F04U
  have hBridge8 : (q11EdgeS002G038082F04U ^ 2) = N3.frac (75310530025142085685382348443837270110639481) (1588565309224051698690396527212512025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082Y = N3.frac (52177339705000000) (252076600201133441) := rfl
  have hInt10 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63542612368962067947615861088500481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52177339705000000 : Int) * (52177339705000000 : Int) * (63542612368962067947615861088500481 : Int) = (2722474778690969487025000000000000 : Int) * 252076600201133441 * 252076600201133441 := rfl
  have hBridge14 : (q11EdgeS002G038082Y * q11EdgeS002G038082Y) = N3.frac (2722474778690969487025000000000000) (63542612368962067947615861088500481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G038082Y ^ 2) = (q11EdgeS002G038082Y * q11EdgeS002G038082Y) := pow_two q11EdgeS002G038082Y
  have hBridge16 : (q11EdgeS002G038082Y ^ 2) = N3.frac (2722474778690969487025000000000000) (63542612368962067947615861088500481) := hBridge15.trans hBridge14
  have hInt17 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63542612368962067947615861088500481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((75310530025142085685382348443837270110639481 : Int) * 63542612368962067947615861088500481 + (2722474778690969487025000000000000 : Int) * 1588565309224051698690396527212512025000000) * (1588565309224051698690396527212512025000000 : Int) = (75378591894609359922557973443837270110639481 : Int) * 1588565309224051698690396527212512025000000 * 63542612368962067947615861088500481 := rfl
  have hBridge21 : ((q11EdgeS002G038082F04U ^ 2) + (q11EdgeS002G038082Y ^ 2)) = N3.frac (75378591894609359922557973443837270110639481) (1588565309224051698690396527212512025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G038082F04LogArgument = N3.frac (75378591894609359922557973443837270110639481) (1588565309224051698690396527212512025000000) := rfl
  have hInt23 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (75378591894609359922557973443837270110639481 : Int) * 1588565309224051698690396527212512025000000 = (75378591894609359922557973443837270110639481 : Int) * 1588565309224051698690396527212512025000000 := rfl
  have hBridge26 : ((q11EdgeS002G038082F04U ^ 2) + (q11EdgeS002G038082Y ^ 2)) = q11EdgeS002G038082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G038082F04AtanArgument_exact : q11EdgeS002G038082F04U / q11EdgeS002G038082Y = q11EdgeS002G038082F04AtanArgument := by
  have hBridge1 : q11EdgeS002G038082F04U = N3.frac (8678163977774451208309) (1260383001005667205000) := rfl
  have hBridge2 : q11EdgeS002G038082Y = N3.frac (52177339705000000) (252076600201133441) := rfl
  have hInt3 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52177339705000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8678163977774451208309 : Int) * 252076600201133441 * (260886698525000000000 : Int) = (8678163977774451208309 : Int) * 1260383001005667205000 * (52177339705000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G038082F04U / q11EdgeS002G038082Y) = N3.frac (8678163977774451208309) (260886698525000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G038082F04AtanArgument = N3.frac (8678163977774451208309) (260886698525000000000) := rfl
  have hInt10 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8678163977774451208309 : Int) * 260886698525000000000 = (8678163977774451208309 : Int) * 260886698525000000000 := rfl
  have hBridge13 : (q11EdgeS002G038082F04U / q11EdgeS002G038082Y) = q11EdgeS002G038082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G038082F04LogK : Int := 6
def q11EdgeS002G038082F04LogDown : Rat := ((815197424055 : Rat) / 1099511627776)
def q11EdgeS002G038082F04LogUp : Rat := ((101899678007 : Rat) / 137438953472)
def q11EdgeS002G038082F04LogY : Rat := ((-284314203721 : Rat) / 1914709051831)
theorem q11EdgeS002G038082F04LogK_exact : logRed q11EdgeS002G038082F04LogArgument = q11EdgeS002G038082F04LogK := by
  have hBridge1 : q11EdgeS002G038082F04LogArgument = N3.frac (75378591894609359922557973443837270110639481) (1588565309224051698690396527212512025000000) := rfl
  have hInt2 : (1588565309224051698690396527212512025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (460900337545208109109202544768991204998921 : Int) * 75378591894609359922557973443837270110639481 + (-21870059887482987932719754832998922382285889 : Int) * 1588565309224051698690396527212512025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G038082F04LogArgument.num = (75378591894609359922557973443837270110639481 : Int) ∧ q11EdgeS002G038082F04LogArgument.den = (1588565309224051698690396527212512025000000 : Nat) := N3.canonical hInt2 (460900337545208109109202544768991204998921) (-21870059887482987932719754832998922382285889) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 75378591894609359922557973443837270110639481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (75378591894609359922557973443837270110639481 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 75378591894609359922557973443837270110639481 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1588565309224051698690396527212512025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1588565309224051698690396527212512025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1588565309224051698690396527212512025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50834089895169654358092688870800384800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (75378591894609359922557973443837270110639481 : Int) * 1 * (50834089895169654358092688870800384800000000 : Int) = (75378591894609359922557973443837270110639481 : Int) * 1588565309224051698690396527212512025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G038082F04LogArgument / pow2z (5 : Int)) = N3.frac (75378591894609359922557973443837270110639481) (50834089895169654358092688870800384800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50834089895169654358092688870800384800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50834089895169654358092688870800384799999999 rfl
  have hInt41 : (4 : Int) * 50834089895169654358092688870800384800000000 < (75378591894609359922557973443837270110639481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22799416103149462335303164848310271131918442 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G038082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G038082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G038082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 75378591894609359922557973443837270110639481 : Int) - (Nat.log2 1588565309224051698690396527212512025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G038082F04LogArgument (5) he hBridge42
theorem q11EdgeS002G038082F04LogDown_exact : rdn (q11EdgeS002G038082F04LogArgument / pow2z q11EdgeS002G038082F04LogK) = q11EdgeS002G038082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G038082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G038082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G038082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082F04LogArgument = N3.frac (75378591894609359922557973443837270110639481) (1588565309224051698690396527212512025000000) := rfl
  have hInt10 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101668179790339308716185377741600769600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75378591894609359922557973443837270110639481 : Int) * 1 * (101668179790339308716185377741600769600000000 : Int) = (75378591894609359922557973443837270110639481 : Int) * 1588565309224051698690396527212512025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082F04LogArgument / pow2z q11EdgeS002G038082F04LogK) = N3.frac (75378591894609359922557973443837270110639481) (101668179790339308716185377741600769600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101668179790339308716185377741600769600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (815197424055 : Int) * 101668179790339308716185377741600769600000000 ≤ (75378591894609359922557973443837270110639481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59522728253445662151216584879854642601824256 rfl
  have hInt18 : (75378591894609359922557973443837270110639481 : Int) * 1099511627776 < ((815197424055 : Int)+1) * 101668179790339308716185377741600769600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42145451536893646564968792861746126998175743 rfl
  have hBridge19 : (rdn (q11EdgeS002G038082F04LogArgument / pow2z q11EdgeS002G038082F04LogK)) = N3.frac (815197424055) 1099511627776 := root129_rdn_cert (815197424055 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G038082F04LogDown = N3.frac (815197424055) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (815197424055 : Int) * 1099511627776 = (815197424055 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G038082F04LogArgument / pow2z q11EdgeS002G038082F04LogK)) = q11EdgeS002G038082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G038082F04LogUp_exact : rup (q11EdgeS002G038082F04LogArgument / pow2z q11EdgeS002G038082F04LogK) = q11EdgeS002G038082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G038082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G038082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G038082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082F04LogArgument = N3.frac (75378591894609359922557973443837270110639481) (1588565309224051698690396527212512025000000) := rfl
  have hInt10 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101668179790339308716185377741600769600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75378591894609359922557973443837270110639481 : Int) * 1 * (101668179790339308716185377741600769600000000 : Int) = (75378591894609359922557973443837270110639481 : Int) * 1588565309224051698690396527212512025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082F04LogArgument / pow2z q11EdgeS002G038082F04LogK) = N3.frac (75378591894609359922557973443837270110639481) (101668179790339308716185377741600769600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101668179790339308716185377741600769600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((815197424056 : Int)-1) * 101668179790339308716185377741600769600000000 < (75378591894609359922557973443837270110639481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59522728253445662151216584879854642601824255 rfl
  have hInt18 : (75378591894609359922557973443837270110639481 : Int) * 1099511627776 ≤ (815197424056 : Int) * 101668179790339308716185377741600769600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42145451536893646564968792861746126998175744 rfl
  have hBridge19 : (rup (q11EdgeS002G038082F04LogArgument / pow2z q11EdgeS002G038082F04LogK)) = N3.frac (815197424056) 1099511627776 := root129_rup_cert (815197424056 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G038082F04LogUp = N3.frac (101899678007) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (815197424056 : Int) * 137438953472 = (101899678007 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G038082F04LogArgument / pow2z q11EdgeS002G038082F04LogK)) = q11EdgeS002G038082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G038082F04LogY_exact : logCoordinate q11EdgeS002G038082F04LogDown = q11EdgeS002G038082F04LogY := by
  have hBridge1 : q11EdgeS002G038082F04LogDown = N3.frac (815197424055) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((815197424055 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-284314203721 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G038082F04LogDown - (1 : Rat)) = N3.frac (-284314203721) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((815197424055 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1914709051831 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G038082F04LogDown + (1 : Rat)) = N3.frac (1914709051831) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1914709051831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1914709051831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-284314203721 : Int) * 1099511627776 * (1914709051831 : Int) = (-284314203721 : Int) * 1099511627776 * (1914709051831 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G038082F04LogDown - (1 : Rat)) / (q11EdgeS002G038082F04LogDown + (1 : Rat))) = N3.frac (-284314203721) (1914709051831) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G038082F04LogDown = ((q11EdgeS002G038082F04LogDown - (1 : Rat)) / (q11EdgeS002G038082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G038082F04LogDown = N3.frac (-284314203721) (1914709051831) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G038082F04LogY = N3.frac (-284314203721) (1914709051831) := rfl
  have hInt23 : (1914709051831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1914709051831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-284314203721 : Int) * 1914709051831 = (-284314203721 : Int) * 1914709051831 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G038082F04LogDown = q11EdgeS002G038082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G038082F04LogH0 : Rat := ((2311819905136163682963048628706376187712426867300657128288144669161156103761135563456853317291486120546571498365809479319967788 : Rat) / 2294727621372581035570619954797481922764044087914060617843862783605651003293700740146619174076260707627968786532958385773245465)
def q11EdgeS002G038082F04LogH1 : Rat := ((211447707544727156493270103519464471550498831556769338627965474298241479783329074831252909866036432803 : Rat) / 625929704767487029524210890895195855895410801564995046434791372004852717718369216258145855881341989065)
def q11EdgeS002G038082F04LogH2 : Rat := ((34693977413729748150635302192525398499047773869844985771010270378349279256928 : Rat) / 170733986753498544926075350747644599939904160767877804869275279749821842476665)
def q11EdgeS002G038082F04LogH3 : Rat := ((1353826926140730897142257812738815964622911795399759 : Rat) / 9314175061741845009354033197732413761879496364893653)
def q11EdgeS002G038082F04LogH4 : Rat := ((41054729382736794101190740 : Rat) / 362944964563193137400803539)
def q11EdgeS002G038082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G038082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G038082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G038082F04LogP1 : Rat := ((80834566437506290245841 : Rat) / 3666110753163567044452561)
def q11EdgeS002G038082F04LogP2 : Rat := ((6534227131139618379996935084690067740217797281 : Rat) / 13440368054461536810034679939007812066204179458721)
def q11EdgeS002G038082F04LogP3 : Rat := ((528191417149861608921294170495859072721520243712278269705280991358321 : Rat) / 49273877850937531003196349422119653662310003107612642097914943650742234481)
def q11EdgeS002G038082F04LogP4 : Rat := ((42696124201321087574143975146488215271697171198801258086243288305346710563003065535610992961 : Rat) / 180643493439390196110883373995727519738935296266953837354918144878745373078894434706535600542955841)
def q11EdgeS002G038082F04LogP5 : Rat := ((3451322688375709647899581045586969288109607503512180122947161917904878020940731201638695293462754973923366810525201 : Rat) / 662259053787180674046354965309518592428295552067549961859700659049249928800490834097148390786799627021058812852224642358801)
def q11EdgeS002G038082F04LogP6 : Rat := ((278986173150779120162534920604573709018025792389672164928190388238862994442983907311097158315582233106846344848044958024074061080615939041 : Rat) / 2427915038469112198765048726364838158632291655578894426656567562424588378374689489792589110610376146558486293337957303095844621264954903324785339361)
theorem q11EdgeS002G038082F04LogH6_exact : hsum (q11EdgeS002G038082F04LogY ^ 2) 6 0 = q11EdgeS002G038082F04LogH6 := by
  have hBridge1 : q11EdgeS002G038082F04LogY = N3.frac (-284314203721) (1914709051831) := rfl
  have hInt2 : (1914709051831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914709051831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3666110753163567044452561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284314203721 : Int) * (-284314203721 : Int) * (3666110753163567044452561 : Int) = (80834566437506290245841 : Int) * 1914709051831 * 1914709051831 := rfl
  have hBridge6 : (q11EdgeS002G038082F04LogY * q11EdgeS002G038082F04LogY) = N3.frac (80834566437506290245841) (3666110753163567044452561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F04LogY ^ 2) = (q11EdgeS002G038082F04LogY * q11EdgeS002G038082F04LogY) := pow_two q11EdgeS002G038082F04LogY
  have hBridge8 : (q11EdgeS002G038082F04LogY ^ 2) = N3.frac (80834566437506290245841) (3666110753163567044452561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G038082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G038082F04LogH5_exact : hsum (q11EdgeS002G038082F04LogY ^ 2) 5 1 = q11EdgeS002G038082F04LogH5 := by
  have hBridge1 : q11EdgeS002G038082F04LogY = N3.frac (-284314203721) (1914709051831) := rfl
  have hInt2 : (1914709051831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914709051831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3666110753163567044452561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284314203721 : Int) * (-284314203721 : Int) * (3666110753163567044452561 : Int) = (80834566437506290245841 : Int) * 1914709051831 * 1914709051831 := rfl
  have hBridge6 : (q11EdgeS002G038082F04LogY * q11EdgeS002G038082F04LogY) = N3.frac (80834566437506290245841) (3666110753163567044452561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F04LogY ^ 2) = (q11EdgeS002G038082F04LogY * q11EdgeS002G038082F04LogY) := pow_two q11EdgeS002G038082F04LogY
  have hBridge8 : (q11EdgeS002G038082F04LogY ^ 2) = N3.frac (80834566437506290245841) (3666110753163567044452561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3666110753163567044452561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80834566437506290245841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3666110753163567044452561 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G038082F04LogY ^ 2) * q11EdgeS002G038082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G038082F04LogY ^ 2) * q11EdgeS002G038082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G038082F04LogY ^ 2) * q11EdgeS002G038082F04LogH6)) = q11EdgeS002G038082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082F04LogY ^ 2) 5 0 q11EdgeS002G038082F04LogH6 q11EdgeS002G038082F04LogH5 q11EdgeS002G038082F04LogH6_exact hBridge32
theorem q11EdgeS002G038082F04LogH4_exact : hsum (q11EdgeS002G038082F04LogY ^ 2) 4 2 = q11EdgeS002G038082F04LogH4 := by
  have hBridge1 : q11EdgeS002G038082F04LogY = N3.frac (-284314203721) (1914709051831) := rfl
  have hInt2 : (1914709051831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914709051831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3666110753163567044452561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284314203721 : Int) * (-284314203721 : Int) * (3666110753163567044452561 : Int) = (80834566437506290245841 : Int) * 1914709051831 * 1914709051831 := rfl
  have hBridge6 : (q11EdgeS002G038082F04LogY * q11EdgeS002G038082F04LogY) = N3.frac (80834566437506290245841) (3666110753163567044452561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F04LogY ^ 2) = (q11EdgeS002G038082F04LogY * q11EdgeS002G038082F04LogY) := pow_two q11EdgeS002G038082F04LogY
  have hBridge8 : (q11EdgeS002G038082F04LogY ^ 2) = N3.frac (80834566437506290245841) (3666110753163567044452561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082F04LogH4 = N3.frac (41054729382736794101190740) (362944964563193137400803539) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3666110753163567044452561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40327218284799237488978171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80834566437506290245841 : Int) * (1 : Int) * (40327218284799237488978171 : Int) = (80834566437506290245841 : Int) * 3666110753163567044452561 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G038082F04LogY ^ 2) * q11EdgeS002G038082F04LogH5) = N3.frac (80834566437506290245841) (40327218284799237488978171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40327218284799237488978171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (362944964563193137400803539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40327218284799237488978171 + (80834566437506290245841 : Int) * 9) * (362944964563193137400803539 : Int) = (41054729382736794101190740 : Int) * 9 * 40327218284799237488978171 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G038082F04LogY ^ 2) * q11EdgeS002G038082F04LogH5)) = N3.frac (41054729382736794101190740) (362944964563193137400803539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (362944964563193137400803539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (362944964563193137400803539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41054729382736794101190740 : Int) * 362944964563193137400803539 = (41054729382736794101190740 : Int) * 362944964563193137400803539 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G038082F04LogY ^ 2) * q11EdgeS002G038082F04LogH5)) = q11EdgeS002G038082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082F04LogY ^ 2) 4 1 q11EdgeS002G038082F04LogH5 q11EdgeS002G038082F04LogH4 q11EdgeS002G038082F04LogH5_exact hBridge32
theorem q11EdgeS002G038082F04LogH3_exact : hsum (q11EdgeS002G038082F04LogY ^ 2) 3 3 = q11EdgeS002G038082F04LogH3 := by
  have hBridge1 : q11EdgeS002G038082F04LogY = N3.frac (-284314203721) (1914709051831) := rfl
  have hInt2 : (1914709051831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914709051831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3666110753163567044452561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284314203721 : Int) * (-284314203721 : Int) * (3666110753163567044452561 : Int) = (80834566437506290245841 : Int) * 1914709051831 * 1914709051831 := rfl
  have hBridge6 : (q11EdgeS002G038082F04LogY * q11EdgeS002G038082F04LogY) = N3.frac (80834566437506290245841) (3666110753163567044452561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F04LogY ^ 2) = (q11EdgeS002G038082F04LogY * q11EdgeS002G038082F04LogY) := pow_two q11EdgeS002G038082F04LogY
  have hBridge8 : (q11EdgeS002G038082F04LogY ^ 2) = N3.frac (80834566437506290245841) (3666110753163567044452561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082F04LogH3 = N3.frac (1353826926140730897142257812738815964622911795399759) (9314175061741845009354033197732413761879496364893653) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082F04LogH4 = N3.frac (41054729382736794101190740) (362944964563193137400803539) := rfl
  have hInt19 : (3666110753163567044452561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (362944964563193137400803539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1330596437391692144193433313961773394554213766413379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80834566437506290245841 : Int) * (41054729382736794101190740 : Int) * (1330596437391692144193433313961773394554213766413379 : Int) = (3318641249862678992689214111006081438385432712340 : Int) * 3666110753163567044452561 * 362944964563193137400803539 := rfl
  have hBridge23 : ((q11EdgeS002G038082F04LogY ^ 2) * q11EdgeS002G038082F04LogH4) = N3.frac (3318641249862678992689214111006081438385432712340) (1330596437391692144193433313961773394554213766413379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1330596437391692144193433313961773394554213766413379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9314175061741845009354033197732413761879496364893653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1330596437391692144193433313961773394554213766413379 + (3318641249862678992689214111006081438385432712340 : Int) * 7) * (9314175061741845009354033197732413761879496364893653 : Int) = (1353826926140730897142257812738815964622911795399759 : Int) * 7 * 1330596437391692144193433313961773394554213766413379 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G038082F04LogY ^ 2) * q11EdgeS002G038082F04LogH4)) = N3.frac (1353826926140730897142257812738815964622911795399759) (9314175061741845009354033197732413761879496364893653) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9314175061741845009354033197732413761879496364893653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9314175061741845009354033197732413761879496364893653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1353826926140730897142257812738815964622911795399759 : Int) * 9314175061741845009354033197732413761879496364893653 = (1353826926140730897142257812738815964622911795399759 : Int) * 9314175061741845009354033197732413761879496364893653 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G038082F04LogY ^ 2) * q11EdgeS002G038082F04LogH4)) = q11EdgeS002G038082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082F04LogY ^ 2) 3 2 q11EdgeS002G038082F04LogH4 q11EdgeS002G038082F04LogH3 q11EdgeS002G038082F04LogH4_exact hBridge32
theorem q11EdgeS002G038082F04LogH2_exact : hsum (q11EdgeS002G038082F04LogY ^ 2) 2 4 = q11EdgeS002G038082F04LogH2 := by
  have hBridge1 : q11EdgeS002G038082F04LogY = N3.frac (-284314203721) (1914709051831) := rfl
  have hInt2 : (1914709051831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914709051831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3666110753163567044452561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284314203721 : Int) * (-284314203721 : Int) * (3666110753163567044452561 : Int) = (80834566437506290245841 : Int) * 1914709051831 * 1914709051831 := rfl
  have hBridge6 : (q11EdgeS002G038082F04LogY * q11EdgeS002G038082F04LogY) = N3.frac (80834566437506290245841) (3666110753163567044452561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F04LogY ^ 2) = (q11EdgeS002G038082F04LogY * q11EdgeS002G038082F04LogY) := pow_two q11EdgeS002G038082F04LogY
  have hBridge8 : (q11EdgeS002G038082F04LogY ^ 2) = N3.frac (80834566437506290245841) (3666110753163567044452561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082F04LogH2 = N3.frac (34693977413729748150635302192525398499047773869844985771010270378349279256928) (170733986753498544926075350747644599939904160767877804869275279749821842476665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082F04LogH3 = N3.frac (1353826926140730897142257812738815964622911795399759) (9314175061741845009354033197732413761879496364893653) := rfl
  have hInt19 : (3666110753163567044452561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9314175061741845009354033197732413761879496364893653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34146797350699708985215070149528919987980832153575560973855055949964368495333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80834566437506290245841 : Int) * (1353826926140730897142257812738815964622911795399759 : Int) * (34146797350699708985215070149528919987980832153575560973855055949964368495333 : Int) = (109436012606007833084046408599295702213388343253884959431042885676982152319 : Int) * 3666110753163567044452561 * 9314175061741845009354033197732413761879496364893653 := rfl
  have hBridge23 : ((q11EdgeS002G038082F04LogY ^ 2) * q11EdgeS002G038082F04LogH3) = N3.frac (109436012606007833084046408599295702213388343253884959431042885676982152319) (34146797350699708985215070149528919987980832153575560973855055949964368495333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34146797350699708985215070149528919987980832153575560973855055949964368495333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (170733986753498544926075350747644599939904160767877804869275279749821842476665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 34146797350699708985215070149528919987980832153575560973855055949964368495333 + (109436012606007833084046408599295702213388343253884959431042885676982152319 : Int) * 5) * (170733986753498544926075350747644599939904160767877804869275279749821842476665 : Int) = (34693977413729748150635302192525398499047773869844985771010270378349279256928 : Int) * 5 * 34146797350699708985215070149528919987980832153575560973855055949964368495333 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G038082F04LogY ^ 2) * q11EdgeS002G038082F04LogH3)) = N3.frac (34693977413729748150635302192525398499047773869844985771010270378349279256928) (170733986753498544926075350747644599939904160767877804869275279749821842476665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (170733986753498544926075350747644599939904160767877804869275279749821842476665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (170733986753498544926075350747644599939904160767877804869275279749821842476665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34693977413729748150635302192525398499047773869844985771010270378349279256928 : Int) * 170733986753498544926075350747644599939904160767877804869275279749821842476665 = (34693977413729748150635302192525398499047773869844985771010270378349279256928 : Int) * 170733986753498544926075350747644599939904160767877804869275279749821842476665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G038082F04LogY ^ 2) * q11EdgeS002G038082F04LogH3)) = q11EdgeS002G038082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082F04LogY ^ 2) 2 3 q11EdgeS002G038082F04LogH3 q11EdgeS002G038082F04LogH2 q11EdgeS002G038082F04LogH3_exact hBridge32
theorem q11EdgeS002G038082F04LogH1_exact : hsum (q11EdgeS002G038082F04LogY ^ 2) 1 5 = q11EdgeS002G038082F04LogH1 := by
  have hBridge1 : q11EdgeS002G038082F04LogY = N3.frac (-284314203721) (1914709051831) := rfl
  have hInt2 : (1914709051831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914709051831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3666110753163567044452561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284314203721 : Int) * (-284314203721 : Int) * (3666110753163567044452561 : Int) = (80834566437506290245841 : Int) * 1914709051831 * 1914709051831 := rfl
  have hBridge6 : (q11EdgeS002G038082F04LogY * q11EdgeS002G038082F04LogY) = N3.frac (80834566437506290245841) (3666110753163567044452561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F04LogY ^ 2) = (q11EdgeS002G038082F04LogY * q11EdgeS002G038082F04LogY) := pow_two q11EdgeS002G038082F04LogY
  have hBridge8 : (q11EdgeS002G038082F04LogY ^ 2) = N3.frac (80834566437506290245841) (3666110753163567044452561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082F04LogH1 = N3.frac (211447707544727156493270103519464471550498831556769338627965474298241479783329074831252909866036432803) (625929704767487029524210890895195855895410801564995046434791372004852717718369216258145855881341989065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082F04LogH2 = N3.frac (34693977413729748150635302192525398499047773869844985771010270378349279256928) (170733986753498544926075350747644599939904160767877804869275279749821842476665) := rfl
  have hInt19 : (3666110753163567044452561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (170733986753498544926075350747644599939904160767877804869275279749821842476665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (625929704767487029524210890895195855895410801564995046434791372004852717718369216258145855881341989065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80834566437506290245841 : Int) * (34693977413729748150635302192525398499047773869844985771010270378349279256928 : Int) * (625929704767487029524210890895195855895410801564995046434791372004852717718369216258145855881341989065 : Int) = (2804472622231479985199806554399186252028564368437656483035016963290573877206002745204291238922436448 : Int) * 3666110753163567044452561 * 170733986753498544926075350747644599939904160767877804869275279749821842476665 := rfl
  have hBridge23 : ((q11EdgeS002G038082F04LogY ^ 2) * q11EdgeS002G038082F04LogH2) = N3.frac (2804472622231479985199806554399186252028564368437656483035016963290573877206002745204291238922436448) (625929704767487029524210890895195855895410801564995046434791372004852717718369216258145855881341989065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (625929704767487029524210890895195855895410801564995046434791372004852717718369216258145855881341989065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (625929704767487029524210890895195855895410801564995046434791372004852717718369216258145855881341989065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 625929704767487029524210890895195855895410801564995046434791372004852717718369216258145855881341989065 + (2804472622231479985199806554399186252028564368437656483035016963290573877206002745204291238922436448 : Int) * 3) * (625929704767487029524210890895195855895410801564995046434791372004852717718369216258145855881341989065 : Int) = (211447707544727156493270103519464471550498831556769338627965474298241479783329074831252909866036432803 : Int) * 3 * 625929704767487029524210890895195855895410801564995046434791372004852717718369216258145855881341989065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G038082F04LogY ^ 2) * q11EdgeS002G038082F04LogH2)) = N3.frac (211447707544727156493270103519464471550498831556769338627965474298241479783329074831252909866036432803) (625929704767487029524210890895195855895410801564995046434791372004852717718369216258145855881341989065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (625929704767487029524210890895195855895410801564995046434791372004852717718369216258145855881341989065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (625929704767487029524210890895195855895410801564995046434791372004852717718369216258145855881341989065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (211447707544727156493270103519464471550498831556769338627965474298241479783329074831252909866036432803 : Int) * 625929704767487029524210890895195855895410801564995046434791372004852717718369216258145855881341989065 = (211447707544727156493270103519464471550498831556769338627965474298241479783329074831252909866036432803 : Int) * 625929704767487029524210890895195855895410801564995046434791372004852717718369216258145855881341989065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G038082F04LogY ^ 2) * q11EdgeS002G038082F04LogH2)) = q11EdgeS002G038082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082F04LogY ^ 2) 1 4 q11EdgeS002G038082F04LogH2 q11EdgeS002G038082F04LogH1 q11EdgeS002G038082F04LogH2_exact hBridge32
theorem q11EdgeS002G038082F04LogH0_exact : hsum (q11EdgeS002G038082F04LogY ^ 2) 0 6 = q11EdgeS002G038082F04LogH0 := by
  have hBridge1 : q11EdgeS002G038082F04LogY = N3.frac (-284314203721) (1914709051831) := rfl
  have hInt2 : (1914709051831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914709051831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3666110753163567044452561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284314203721 : Int) * (-284314203721 : Int) * (3666110753163567044452561 : Int) = (80834566437506290245841 : Int) * 1914709051831 * 1914709051831 := rfl
  have hBridge6 : (q11EdgeS002G038082F04LogY * q11EdgeS002G038082F04LogY) = N3.frac (80834566437506290245841) (3666110753163567044452561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F04LogY ^ 2) = (q11EdgeS002G038082F04LogY * q11EdgeS002G038082F04LogY) := pow_two q11EdgeS002G038082F04LogY
  have hBridge8 : (q11EdgeS002G038082F04LogY ^ 2) = N3.frac (80834566437506290245841) (3666110753163567044452561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082F04LogH0 = N3.frac (2311819905136163682963048628706376187712426867300657128288144669161156103761135563456853317291486120546571498365809479319967788) (2294727621372581035570619954797481922764044087914060617843862783605651003293700740146619174076260707627968786532958385773245465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082F04LogH1 = N3.frac (211447707544727156493270103519464471550498831556769338627965474298241479783329074831252909866036432803) (625929704767487029524210890895195855895410801564995046434791372004852717718369216258145855881341989065) := rfl
  have hInt19 : (3666110753163567044452561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (625929704767487029524210890895195855895410801564995046434791372004852717718369216258145855881341989065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2294727621372581035570619954797481922764044087914060617843862783605651003293700740146619174076260707627968786532958385773245465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80834566437506290245841 : Int) * (211447707544727156493270103519464471550498831556769338627965474298241479783329074831252909866036432803 : Int) * (2294727621372581035570619954797481922764044087914060617843862783605651003293700740146619174076260707627968786532958385773245465 : Int) = (17092283763582647392428673908894264948382779386596510444281885555505100467434823310234143215225412918602711832851093546722323 : Int) * 3666110753163567044452561 * 625929704767487029524210890895195855895410801564995046434791372004852717718369216258145855881341989065 := rfl
  have hBridge23 : ((q11EdgeS002G038082F04LogY ^ 2) * q11EdgeS002G038082F04LogH1) = N3.frac (17092283763582647392428673908894264948382779386596510444281885555505100467434823310234143215225412918602711832851093546722323) (2294727621372581035570619954797481922764044087914060617843862783605651003293700740146619174076260707627968786532958385773245465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2294727621372581035570619954797481922764044087914060617843862783605651003293700740146619174076260707627968786532958385773245465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2294727621372581035570619954797481922764044087914060617843862783605651003293700740146619174076260707627968786532958385773245465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2294727621372581035570619954797481922764044087914060617843862783605651003293700740146619174076260707627968786532958385773245465 + (17092283763582647392428673908894264948382779386596510444281885555505100467434823310234143215225412918602711832851093546722323 : Int) * 1) * (2294727621372581035570619954797481922764044087914060617843862783605651003293700740146619174076260707627968786532958385773245465 : Int) = (2311819905136163682963048628706376187712426867300657128288144669161156103761135563456853317291486120546571498365809479319967788 : Int) * 1 * 2294727621372581035570619954797481922764044087914060617843862783605651003293700740146619174076260707627968786532958385773245465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G038082F04LogY ^ 2) * q11EdgeS002G038082F04LogH1)) = N3.frac (2311819905136163682963048628706376187712426867300657128288144669161156103761135563456853317291486120546571498365809479319967788) (2294727621372581035570619954797481922764044087914060617843862783605651003293700740146619174076260707627968786532958385773245465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2294727621372581035570619954797481922764044087914060617843862783605651003293700740146619174076260707627968786532958385773245465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2294727621372581035570619954797481922764044087914060617843862783605651003293700740146619174076260707627968786532958385773245465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2311819905136163682963048628706376187712426867300657128288144669161156103761135563456853317291486120546571498365809479319967788 : Int) * 2294727621372581035570619954797481922764044087914060617843862783605651003293700740146619174076260707627968786532958385773245465 = (2311819905136163682963048628706376187712426867300657128288144669161156103761135563456853317291486120546571498365809479319967788 : Int) * 2294727621372581035570619954797481922764044087914060617843862783605651003293700740146619174076260707627968786532958385773245465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G038082F04LogY ^ 2) * q11EdgeS002G038082F04LogH1)) = q11EdgeS002G038082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082F04LogY ^ 2) 0 5 q11EdgeS002G038082F04LogH1 q11EdgeS002G038082F04LogH0 q11EdgeS002G038082F04LogH1_exact hBridge32
theorem q11EdgeS002G038082F04LogP0_exact : (q11EdgeS002G038082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G038082F04LogP0 := by
  have hBridge1 : q11EdgeS002G038082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G038082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G038082F04LogP1_exact : (q11EdgeS002G038082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G038082F04LogP1 := by
  have hBridge1 : q11EdgeS002G038082F04LogP1 = N3.frac (80834566437506290245841) (3666110753163567044452561) := rfl
  have hBridge2 : q11EdgeS002G038082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G038082F04LogY = N3.frac (-284314203721) (1914709051831) := rfl
  have hInt4 : (1914709051831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1914709051831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3666110753163567044452561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-284314203721 : Int) * (-284314203721 : Int) * (3666110753163567044452561 : Int) = (80834566437506290245841 : Int) * 1914709051831 * 1914709051831 := rfl
  have hBridge8 : (q11EdgeS002G038082F04LogY * q11EdgeS002G038082F04LogY) = N3.frac (80834566437506290245841) (3666110753163567044452561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082F04LogY ^ 2) = (q11EdgeS002G038082F04LogY * q11EdgeS002G038082F04LogY) := pow_two q11EdgeS002G038082F04LogY
  have hBridge10 : (q11EdgeS002G038082F04LogY ^ 2) = N3.frac (80834566437506290245841) (3666110753163567044452561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3666110753163567044452561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3666110753163567044452561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (80834566437506290245841 : Int) * (3666110753163567044452561 : Int) = (80834566437506290245841 : Int) * 1 * 3666110753163567044452561 := rfl
  have hBridge15 : (q11EdgeS002G038082F04LogP0 * (q11EdgeS002G038082F04LogY ^ 2)) = N3.frac (80834566437506290245841) (3666110753163567044452561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3666110753163567044452561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3666110753163567044452561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (80834566437506290245841 : Int) * 3666110753163567044452561 = (80834566437506290245841 : Int) * 3666110753163567044452561 := rfl
  have hBridge19 : (q11EdgeS002G038082F04LogP0 * (q11EdgeS002G038082F04LogY ^ 2)) = q11EdgeS002G038082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082F04LogY ^ 2) 0 q11EdgeS002G038082F04LogP0 q11EdgeS002G038082F04LogP1 q11EdgeS002G038082F04LogP0_exact hBridge19
theorem q11EdgeS002G038082F04LogP2_exact : (q11EdgeS002G038082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G038082F04LogP2 := by
  have hBridge1 : q11EdgeS002G038082F04LogP2 = N3.frac (6534227131139618379996935084690067740217797281) (13440368054461536810034679939007812066204179458721) := rfl
  have hBridge2 : q11EdgeS002G038082F04LogP1 = N3.frac (80834566437506290245841) (3666110753163567044452561) := rfl
  have hBridge3 : q11EdgeS002G038082F04LogY = N3.frac (-284314203721) (1914709051831) := rfl
  have hInt4 : (1914709051831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1914709051831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3666110753163567044452561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-284314203721 : Int) * (-284314203721 : Int) * (3666110753163567044452561 : Int) = (80834566437506290245841 : Int) * 1914709051831 * 1914709051831 := rfl
  have hBridge8 : (q11EdgeS002G038082F04LogY * q11EdgeS002G038082F04LogY) = N3.frac (80834566437506290245841) (3666110753163567044452561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082F04LogY ^ 2) = (q11EdgeS002G038082F04LogY * q11EdgeS002G038082F04LogY) := pow_two q11EdgeS002G038082F04LogY
  have hBridge10 : (q11EdgeS002G038082F04LogY ^ 2) = N3.frac (80834566437506290245841) (3666110753163567044452561) := hBridge9.trans hBridge8
  have hInt11 : (3666110753163567044452561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3666110753163567044452561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13440368054461536810034679939007812066204179458721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (80834566437506290245841 : Int) * (80834566437506290245841 : Int) * (13440368054461536810034679939007812066204179458721 : Int) = (6534227131139618379996935084690067740217797281 : Int) * 3666110753163567044452561 * 3666110753163567044452561 := rfl
  have hBridge15 : (q11EdgeS002G038082F04LogP1 * (q11EdgeS002G038082F04LogY ^ 2)) = N3.frac (6534227131139618379996935084690067740217797281) (13440368054461536810034679939007812066204179458721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13440368054461536810034679939007812066204179458721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13440368054461536810034679939007812066204179458721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6534227131139618379996935084690067740217797281 : Int) * 13440368054461536810034679939007812066204179458721 = (6534227131139618379996935084690067740217797281 : Int) * 13440368054461536810034679939007812066204179458721 := rfl
  have hBridge19 : (q11EdgeS002G038082F04LogP1 * (q11EdgeS002G038082F04LogY ^ 2)) = q11EdgeS002G038082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082F04LogY ^ 2) 1 q11EdgeS002G038082F04LogP1 q11EdgeS002G038082F04LogP2 q11EdgeS002G038082F04LogP1_exact hBridge19
theorem q11EdgeS002G038082F04LogP3_exact : (q11EdgeS002G038082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G038082F04LogP3 := by
  have hBridge1 : q11EdgeS002G038082F04LogP3 = N3.frac (528191417149861608921294170495859072721520243712278269705280991358321) (49273877850937531003196349422119653662310003107612642097914943650742234481) := rfl
  have hBridge2 : q11EdgeS002G038082F04LogP2 = N3.frac (6534227131139618379996935084690067740217797281) (13440368054461536810034679939007812066204179458721) := rfl
  have hBridge3 : q11EdgeS002G038082F04LogY = N3.frac (-284314203721) (1914709051831) := rfl
  have hInt4 : (1914709051831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1914709051831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3666110753163567044452561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-284314203721 : Int) * (-284314203721 : Int) * (3666110753163567044452561 : Int) = (80834566437506290245841 : Int) * 1914709051831 * 1914709051831 := rfl
  have hBridge8 : (q11EdgeS002G038082F04LogY * q11EdgeS002G038082F04LogY) = N3.frac (80834566437506290245841) (3666110753163567044452561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082F04LogY ^ 2) = (q11EdgeS002G038082F04LogY * q11EdgeS002G038082F04LogY) := pow_two q11EdgeS002G038082F04LogY
  have hBridge10 : (q11EdgeS002G038082F04LogY ^ 2) = N3.frac (80834566437506290245841) (3666110753163567044452561) := hBridge9.trans hBridge8
  have hInt11 : (13440368054461536810034679939007812066204179458721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3666110753163567044452561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49273877850937531003196349422119653662310003107612642097914943650742234481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6534227131139618379996935084690067740217797281 : Int) * (80834566437506290245841 : Int) * (49273877850937531003196349422119653662310003107612642097914943650742234481 : Int) = (528191417149861608921294170495859072721520243712278269705280991358321 : Int) * 13440368054461536810034679939007812066204179458721 * 3666110753163567044452561 := rfl
  have hBridge15 : (q11EdgeS002G038082F04LogP2 * (q11EdgeS002G038082F04LogY ^ 2)) = N3.frac (528191417149861608921294170495859072721520243712278269705280991358321) (49273877850937531003196349422119653662310003107612642097914943650742234481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49273877850937531003196349422119653662310003107612642097914943650742234481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49273877850937531003196349422119653662310003107612642097914943650742234481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (528191417149861608921294170495859072721520243712278269705280991358321 : Int) * 49273877850937531003196349422119653662310003107612642097914943650742234481 = (528191417149861608921294170495859072721520243712278269705280991358321 : Int) * 49273877850937531003196349422119653662310003107612642097914943650742234481 := rfl
  have hBridge19 : (q11EdgeS002G038082F04LogP2 * (q11EdgeS002G038082F04LogY ^ 2)) = q11EdgeS002G038082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082F04LogY ^ 2) 2 q11EdgeS002G038082F04LogP2 q11EdgeS002G038082F04LogP3 q11EdgeS002G038082F04LogP2_exact hBridge19
theorem q11EdgeS002G038082F04LogP4_exact : (q11EdgeS002G038082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G038082F04LogP4 := by
  have hBridge1 : q11EdgeS002G038082F04LogP4 = N3.frac (42696124201321087574143975146488215271697171198801258086243288305346710563003065535610992961) (180643493439390196110883373995727519738935296266953837354918144878745373078894434706535600542955841) := rfl
  have hBridge2 : q11EdgeS002G038082F04LogP3 = N3.frac (528191417149861608921294170495859072721520243712278269705280991358321) (49273877850937531003196349422119653662310003107612642097914943650742234481) := rfl
  have hBridge3 : q11EdgeS002G038082F04LogY = N3.frac (-284314203721) (1914709051831) := rfl
  have hInt4 : (1914709051831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1914709051831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3666110753163567044452561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-284314203721 : Int) * (-284314203721 : Int) * (3666110753163567044452561 : Int) = (80834566437506290245841 : Int) * 1914709051831 * 1914709051831 := rfl
  have hBridge8 : (q11EdgeS002G038082F04LogY * q11EdgeS002G038082F04LogY) = N3.frac (80834566437506290245841) (3666110753163567044452561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082F04LogY ^ 2) = (q11EdgeS002G038082F04LogY * q11EdgeS002G038082F04LogY) := pow_two q11EdgeS002G038082F04LogY
  have hBridge10 : (q11EdgeS002G038082F04LogY ^ 2) = N3.frac (80834566437506290245841) (3666110753163567044452561) := hBridge9.trans hBridge8
  have hInt11 : (49273877850937531003196349422119653662310003107612642097914943650742234481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3666110753163567044452561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (180643493439390196110883373995727519738935296266953837354918144878745373078894434706535600542955841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (528191417149861608921294170495859072721520243712278269705280991358321 : Int) * (80834566437506290245841 : Int) * (180643493439390196110883373995727519738935296266953837354918144878745373078894434706535600542955841 : Int) = (42696124201321087574143975146488215271697171198801258086243288305346710563003065535610992961 : Int) * 49273877850937531003196349422119653662310003107612642097914943650742234481 * 3666110753163567044452561 := rfl
  have hBridge15 : (q11EdgeS002G038082F04LogP3 * (q11EdgeS002G038082F04LogY ^ 2)) = N3.frac (42696124201321087574143975146488215271697171198801258086243288305346710563003065535610992961) (180643493439390196110883373995727519738935296266953837354918144878745373078894434706535600542955841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (180643493439390196110883373995727519738935296266953837354918144878745373078894434706535600542955841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (180643493439390196110883373995727519738935296266953837354918144878745373078894434706535600542955841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42696124201321087574143975146488215271697171198801258086243288305346710563003065535610992961 : Int) * 180643493439390196110883373995727519738935296266953837354918144878745373078894434706535600542955841 = (42696124201321087574143975146488215271697171198801258086243288305346710563003065535610992961 : Int) * 180643493439390196110883373995727519738935296266953837354918144878745373078894434706535600542955841 := rfl
  have hBridge19 : (q11EdgeS002G038082F04LogP3 * (q11EdgeS002G038082F04LogY ^ 2)) = q11EdgeS002G038082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082F04LogY ^ 2) 3 q11EdgeS002G038082F04LogP3 q11EdgeS002G038082F04LogP4 q11EdgeS002G038082F04LogP3_exact hBridge19
theorem q11EdgeS002G038082F04LogP5_exact : (q11EdgeS002G038082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G038082F04LogP5 := by
  have hBridge1 : q11EdgeS002G038082F04LogP5 = N3.frac (3451322688375709647899581045586969288109607503512180122947161917904878020940731201638695293462754973923366810525201) (662259053787180674046354965309518592428295552067549961859700659049249928800490834097148390786799627021058812852224642358801) := rfl
  have hBridge2 : q11EdgeS002G038082F04LogP4 = N3.frac (42696124201321087574143975146488215271697171198801258086243288305346710563003065535610992961) (180643493439390196110883373995727519738935296266953837354918144878745373078894434706535600542955841) := rfl
  have hBridge3 : q11EdgeS002G038082F04LogY = N3.frac (-284314203721) (1914709051831) := rfl
  have hInt4 : (1914709051831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1914709051831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3666110753163567044452561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-284314203721 : Int) * (-284314203721 : Int) * (3666110753163567044452561 : Int) = (80834566437506290245841 : Int) * 1914709051831 * 1914709051831 := rfl
  have hBridge8 : (q11EdgeS002G038082F04LogY * q11EdgeS002G038082F04LogY) = N3.frac (80834566437506290245841) (3666110753163567044452561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082F04LogY ^ 2) = (q11EdgeS002G038082F04LogY * q11EdgeS002G038082F04LogY) := pow_two q11EdgeS002G038082F04LogY
  have hBridge10 : (q11EdgeS002G038082F04LogY ^ 2) = N3.frac (80834566437506290245841) (3666110753163567044452561) := hBridge9.trans hBridge8
  have hInt11 : (180643493439390196110883373995727519738935296266953837354918144878745373078894434706535600542955841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3666110753163567044452561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (662259053787180674046354965309518592428295552067549961859700659049249928800490834097148390786799627021058812852224642358801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42696124201321087574143975146488215271697171198801258086243288305346710563003065535610992961 : Int) * (80834566437506290245841 : Int) * (662259053787180674046354965309518592428295552067549961859700659049249928800490834097148390786799627021058812852224642358801 : Int) = (3451322688375709647899581045586969288109607503512180122947161917904878020940731201638695293462754973923366810525201 : Int) * 180643493439390196110883373995727519738935296266953837354918144878745373078894434706535600542955841 * 3666110753163567044452561 := rfl
  have hBridge15 : (q11EdgeS002G038082F04LogP4 * (q11EdgeS002G038082F04LogY ^ 2)) = N3.frac (3451322688375709647899581045586969288109607503512180122947161917904878020940731201638695293462754973923366810525201) (662259053787180674046354965309518592428295552067549961859700659049249928800490834097148390786799627021058812852224642358801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (662259053787180674046354965309518592428295552067549961859700659049249928800490834097148390786799627021058812852224642358801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (662259053787180674046354965309518592428295552067549961859700659049249928800490834097148390786799627021058812852224642358801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3451322688375709647899581045586969288109607503512180122947161917904878020940731201638695293462754973923366810525201 : Int) * 662259053787180674046354965309518592428295552067549961859700659049249928800490834097148390786799627021058812852224642358801 = (3451322688375709647899581045586969288109607503512180122947161917904878020940731201638695293462754973923366810525201 : Int) * 662259053787180674046354965309518592428295552067549961859700659049249928800490834097148390786799627021058812852224642358801 := rfl
  have hBridge19 : (q11EdgeS002G038082F04LogP4 * (q11EdgeS002G038082F04LogY ^ 2)) = q11EdgeS002G038082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082F04LogY ^ 2) 4 q11EdgeS002G038082F04LogP4 q11EdgeS002G038082F04LogP5 q11EdgeS002G038082F04LogP4_exact hBridge19
theorem q11EdgeS002G038082F04LogP6_exact : (q11EdgeS002G038082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G038082F04LogP6 := by
  have hBridge1 : q11EdgeS002G038082F04LogP6 = N3.frac (278986173150779120162534920604573709018025792389672164928190388238862994442983907311097158315582233106846344848044958024074061080615939041) (2427915038469112198765048726364838158632291655578894426656567562424588378374689489792589110610376146558486293337957303095844621264954903324785339361) := rfl
  have hBridge2 : q11EdgeS002G038082F04LogP5 = N3.frac (3451322688375709647899581045586969288109607503512180122947161917904878020940731201638695293462754973923366810525201) (662259053787180674046354965309518592428295552067549961859700659049249928800490834097148390786799627021058812852224642358801) := rfl
  have hBridge3 : q11EdgeS002G038082F04LogY = N3.frac (-284314203721) (1914709051831) := rfl
  have hInt4 : (1914709051831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1914709051831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3666110753163567044452561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-284314203721 : Int) * (-284314203721 : Int) * (3666110753163567044452561 : Int) = (80834566437506290245841 : Int) * 1914709051831 * 1914709051831 := rfl
  have hBridge8 : (q11EdgeS002G038082F04LogY * q11EdgeS002G038082F04LogY) = N3.frac (80834566437506290245841) (3666110753163567044452561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082F04LogY ^ 2) = (q11EdgeS002G038082F04LogY * q11EdgeS002G038082F04LogY) := pow_two q11EdgeS002G038082F04LogY
  have hBridge10 : (q11EdgeS002G038082F04LogY ^ 2) = N3.frac (80834566437506290245841) (3666110753163567044452561) := hBridge9.trans hBridge8
  have hInt11 : (662259053787180674046354965309518592428295552067549961859700659049249928800490834097148390786799627021058812852224642358801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3666110753163567044452561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2427915038469112198765048726364838158632291655578894426656567562424588378374689489792589110610376146558486293337957303095844621264954903324785339361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3451322688375709647899581045586969288109607503512180122947161917904878020940731201638695293462754973923366810525201 : Int) * (80834566437506290245841 : Int) * (2427915038469112198765048726364838158632291655578894426656567562424588378374689489792589110610376146558486293337957303095844621264954903324785339361 : Int) = (278986173150779120162534920604573709018025792389672164928190388238862994442983907311097158315582233106846344848044958024074061080615939041 : Int) * 662259053787180674046354965309518592428295552067549961859700659049249928800490834097148390786799627021058812852224642358801 * 3666110753163567044452561 := rfl
  have hBridge15 : (q11EdgeS002G038082F04LogP5 * (q11EdgeS002G038082F04LogY ^ 2)) = N3.frac (278986173150779120162534920604573709018025792389672164928190388238862994442983907311097158315582233106846344848044958024074061080615939041) (2427915038469112198765048726364838158632291655578894426656567562424588378374689489792589110610376146558486293337957303095844621264954903324785339361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2427915038469112198765048726364838158632291655578894426656567562424588378374689489792589110610376146558486293337957303095844621264954903324785339361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2427915038469112198765048726364838158632291655578894426656567562424588378374689489792589110610376146558486293337957303095844621264954903324785339361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (278986173150779120162534920604573709018025792389672164928190388238862994442983907311097158315582233106846344848044958024074061080615939041 : Int) * 2427915038469112198765048726364838158632291655578894426656567562424588378374689489792589110610376146558486293337957303095844621264954903324785339361 = (278986173150779120162534920604573709018025792389672164928190388238862994442983907311097158315582233106846344848044958024074061080615939041 : Int) * 2427915038469112198765048726364838158632291655578894426656567562424588378374689489792589110610376146558486293337957303095844621264954903324785339361 := rfl
  have hBridge19 : (q11EdgeS002G038082F04LogP5 * (q11EdgeS002G038082F04LogY ^ 2)) = q11EdgeS002G038082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082F04LogY ^ 2) 5 q11EdgeS002G038082F04LogP5 q11EdgeS002G038082F04LogP6 q11EdgeS002G038082F04LogP5_exact hBridge19
def q11EdgeS002G038082F04LogPositive : QI := ⟨((4243776255499 : Rat) / 1099511627776), ((2121888127789 : Rat) / 549755813888)⟩
theorem q11EdgeS002G038082F04LogPositive_exact : logPos q11EdgeS002G038082F04LogArgument q11EdgeS002G038082F04LogK = q11EdgeS002G038082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G038082F04LogArgument q11EdgeS002G038082F04LogK q11EdgeS002G038082F04LogDown q11EdgeS002G038082F04LogUp q11EdgeS002G038082F04LogY q11EdgeS002G038082F04LogH0 q11EdgeS002G038082F04LogP6 q11EdgeS002G038082F04LogPositive
    q11EdgeS002G038082F04LogDown_exact q11EdgeS002G038082F04LogUp_exact q11EdgeS002G038082F04LogY_exact q11EdgeS002G038082F04LogH0_exact q11EdgeS002G038082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082F04LogDown = N3.frac (815197424055) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G038082F04LogUp = N3.frac (101899678007) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G038082F04LogY = N3.frac (-284314203721) (1914709051831) := rfl
  have hBridge7 : q11EdgeS002G038082F04LogH0 = N3.frac (2311819905136163682963048628706376187712426867300657128288144669161156103761135563456853317291486120546571498365809479319967788) (2294727621372581035570619954797481922764044087914060617843862783605651003293700740146619174076260707627968786532958385773245465) := rfl
  have hBridge8 : q11EdgeS002G038082F04LogP6 = N3.frac (278986173150779120162534920604573709018025792389672164928190388238862994442983907311097158315582233106846344848044958024074061080615939041) (2427915038469112198765048726364838158632291655578894426656567562424588378374689489792589110610376146558486293337957303095844621264954903324785339361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (815197424055 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 815197424054 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G038082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1914709051831 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1914709051830 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-284314203721 : Int) * 1 < (0 : Int) * 1914709051831 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 284314203720 rfl
  have hBridge16 : q11EdgeS002G038082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G038082F04LogY) = N3.frac (284314203721) (1914709051831) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-284314203721) (1914709051831))
  have hInt18 : (1914709051831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2294727621372581035570619954797481922764044087914060617843862783605651003293700740146619174076260707627968786532958385773245465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4393735748128700605398633817691134691961905630309012212204880550000044363929975602181196114715801474788309224358984392655271144057770696415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-284314203721 : Int) * (2311819905136163682963048628706376187712426867300657128288144669161156103761135563456853317291486120546571498365809479319967788 : Int) * (4393735748128700605398633817691134691961905630309012212204880550000044363929975602181196114715801474788309224358984392655271144057770696415 : Int) = (-657283235475146135602357864737254328124934269313032864129286395457005082664626110910969917046026236815921892854468974884450258220589739148 : Int) * 1914709051831 * 2294727621372581035570619954797481922764044087914060617843862783605651003293700740146619174076260707627968786532958385773245465 := rfl
  have hBridge22 : (q11EdgeS002G038082F04LogY * q11EdgeS002G038082F04LogH0) = N3.frac (-657283235475146135602357864737254328124934269313032864129286395457005082664626110910969917046026236815921892854468974884450258220589739148) (4393735748128700605398633817691134691961905630309012212204880550000044363929975602181196114715801474788309224358984392655271144057770696415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4393735748128700605398633817691134691961905630309012212204880550000044363929975602181196114715801474788309224358984392655271144057770696415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4393735748128700605398633817691134691961905630309012212204880550000044363929975602181196114715801474788309224358984392655271144057770696415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-657283235475146135602357864737254328124934269313032864129286395457005082664626110910969917046026236815921892854468974884450258220589739148 : Int) * (4393735748128700605398633817691134691961905630309012212204880550000044363929975602181196114715801474788309224358984392655271144057770696415 : Int) = (-1314566470950292271204715729474508656249868538626065728258572790914010165329252221821939834092052473631843785708937949768900516441179478296 : Int) * 1 * 4393735748128700605398633817691134691961905630309012212204880550000044363929975602181196114715801474788309224358984392655271144057770696415 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G038082F04LogY * q11EdgeS002G038082F04LogH0)) = N3.frac (-1314566470950292271204715729474508656249868538626065728258572790914010165329252221821939834092052473631843785708937949768900516441179478296) (4393735748128700605398633817691134691961905630309012212204880550000044363929975602181196114715801474788309224358984392655271144057770696415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1914709051831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2427915038469112198765048726364838158632291655578894426656567562424588378374689489792589110610376146558486293337957303095844621264954903324785339361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4648750901233419707877782056000533442092603123632118169078846848918974517398263577849809448827368893247258784503729959853006535698323102773974006569509873419991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (284314203721 : Int) * (278986173150779120162534920604573709018025792389672164928190388238862994442983907311097158315582233106846344848044958024074061080615939041 : Int) * (4648750901233419707877782056000533442092603123632118169078846848918974517398263577849809448827368893247258784503729959853006535698323102773974006569509873419991 : Int) = (79319731668532795219764092048545329990111559998709703315796633377618175811470617542371858793360636232268022448971272984223486224466037496662591371561 : Int) * 1914709051831 * 2427915038469112198765048726364838158632291655578894426656567562424588378374689489792589110610376146558486293337957303095844621264954903324785339361 := rfl
  have hBridge32 : ((-q11EdgeS002G038082F04LogY) * q11EdgeS002G038082F04LogP6) = N3.frac (79319731668532795219764092048545329990111559998709703315796633377618175811470617542371858793360636232268022448971272984223486224466037496662591371561) (4648750901233419707877782056000533442092603123632118169078846848918974517398263577849809448827368893247258784503729959853006535698323102773974006569509873419991) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1914709051831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1914709051831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3666110753163567044452561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-284314203721 : Int) * (-284314203721 : Int) * (3666110753163567044452561 : Int) = (80834566437506290245841 : Int) * 1914709051831 * 1914709051831 := rfl
  have hBridge37 : (q11EdgeS002G038082F04LogY * q11EdgeS002G038082F04LogY) = N3.frac (80834566437506290245841) (3666110753163567044452561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G038082F04LogY ^ 2) = (q11EdgeS002G038082F04LogY * q11EdgeS002G038082F04LogY) := pow_two q11EdgeS002G038082F04LogY
  have hBridge39 : (q11EdgeS002G038082F04LogY ^ 2) = N3.frac (80834566437506290245841) (3666110753163567044452561) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3666110753163567044452561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3666110753163567044452561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3666110753163567044452561 - (80834566437506290245841 : Int) * 1) * (3666110753163567044452561 : Int) = (3585276186726060754206720 : Int) * 1 * 3666110753163567044452561 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G038082F04LogY ^ 2)) = N3.frac (3585276186726060754206720) (3666110753163567044452561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4648750901233419707877782056000533442092603123632118169078846848918974517398263577849809448827368893247258784503729959853006535698323102773974006569509873419991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3666110753163567044452561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4546249970716549331812656960447747256507992857685642600387506083860289736237119398633682466643340559196977382000450252474486464019713757195977008798788558520320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3585276186726060754206720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (79319731668532795219764092048545329990111559998709703315796633377618175811470617542371858793360636232268022448971272984223486224466037496662591371561 : Int) * 3666110753163567044452561 * (4546249970716549331812656960447747256507992857685642600387506083860289736237119398633682466643340559196977382000450252474486464019713757195977008798788558520320 : Int) = (79319731668532795219764092048545329990111559998709703315796633377618175811470617542371858793360636232268022448971272984223486224466037496662591371561 : Int) * 4648750901233419707877782056000533442092603123632118169078846848918974517398263577849809448827368893247258784503729959853006535698323102773974006569509873419991 * (3585276186726060754206720 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G038082F04LogY) * q11EdgeS002G038082F04LogP6) / ((1 : Rat) - (q11EdgeS002G038082F04LogY ^ 2))) = N3.frac (79319731668532795219764092048545329990111559998709703315796633377618175811470617542371858793360636232268022448971272984223486224466037496662591371561) (4546249970716549331812656960447747256507992857685642600387506083860289736237119398633682466643340559196977382000450252474486464019713757195977008798788558520320) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4546249970716549331812656960447747256507992857685642600387506083860289736237119398633682466643340559196977382000450252474486464019713757195977008798788558520320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2273124985358274665906328480223873628253996428842821300193753041930144868118559699316841233321670279598488691000225126237243232009856878597988504399394279260160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (79319731668532795219764092048545329990111559998709703315796633377618175811470617542371858793360636232268022448971272984223486224466037496662591371561 : Int) * (2273124985358274665906328480223873628253996428842821300193753041930144868118559699316841233321670279598488691000225126237243232009856878597988504399394279260160 : Int) = (79319731668532795219764092048545329990111559998709703315796633377618175811470617542371858793360636232268022448971272984223486224466037496662591371561 : Int) * 1 * 4546249970716549331812656960447747256507992857685642600387506083860289736237119398633682466643340559196977382000450252474486464019713757195977008798788558520320 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G038082F04LogY) * q11EdgeS002G038082F04LogP6) / ((1 : Rat) - (q11EdgeS002G038082F04LogY ^ 2)))) = N3.frac (79319731668532795219764092048545329990111559998709703315796633377618175811470617542371858793360636232268022448971272984223486224466037496662591371561) (2273124985358274665906328480223873628253996428842821300193753041930144868118559699316841233321670279598488691000225126237243232009856878597988504399394279260160) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS002G038082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS002G038082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G038082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G038082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((101899678007 : Int) * 1099511627776 - (815197424055 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G038082F04LogUp - q11EdgeS002G038082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (815197424055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (815197424055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (815197424055 : Int) = (1 : Int) * 1099511627776 * (815197424055 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G038082F04LogUp - q11EdgeS002G038082F04LogDown) / q11EdgeS002G038082F04LogDown) = N3.frac (1) (815197424055) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (4393735748128700605398633817691134691961905630309012212204880550000044363929975602181196114715801474788309224358984392655271144057770696415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2273124985358274665906328480223873628253996428842821300193753041930144868118559699316841233321670279598488691000225126237243232009856878597988504399394279260160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (15002624903364612794981767969477565946476376430362620581278770076738956129582494015491152139923023845350025360601485833165805331265055398746724129036002243117056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1314566470950292271204715729474508656249868538626065728258572790914010165329252221821939834092052473631843785708937949768900516441179478296 : Int) * 2273124985358274665906328480223873628253996428842821300193753041930144868118559699316841233321670279598488691000225126237243232009856878597988504399394279260160 - (79319731668532795219764092048545329990111559998709703315796633377618175811470617542371858793360636232268022448971272984223486224466037496662591371561 : Int) * 4393735748128700605398633817691134691961905630309012212204880550000044363929975602181196114715801474788309224358984392655271144057770696415) * (15002624903364612794981767969477565946476376430362620581278770076738956129582494015491152139923023845350025360601485833165805331265055398746724129036002243117056 : Int) = (-4488651299729794793815322467127287758477422369839432874440913097721702155908864319618711911307371005705879611600162341943518863343337810015811030788107404897397 : Int) * 4393735748128700605398633817691134691961905630309012212204880550000044363929975602181196114715801474788309224358984392655271144057770696415 * 2273124985358274665906328480223873628253996428842821300193753041930144868118559699316841233321670279598488691000225126237243232009856878597988504399394279260160 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G038082F04LogY * q11EdgeS002G038082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G038082F04LogY) * q11EdgeS002G038082F04LogP6) / ((1 : Rat) - (q11EdgeS002G038082F04LogY ^ 2))))) = N3.frac (-4488651299729794793815322467127287758477422369839432874440913097721702155908864319618711911307371005705879611600162341943518863343337810015811030788107404897397) (15002624903364612794981767969477565946476376430362620581278770076738956129582494015491152139923023845350025360601485833165805331265055398746724129036002243117056) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G038082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (15002624903364612794981767969477565946476376430362620581278770076738956129582494015491152139923023845350025360601485833165805331265055398746724129036002243117056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (7153809024507814786425479874361784909475506034070310869826684034699895920554396636720253057443153307604801826763861576636221566803481768964159073369980928000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4488651299729794793815322467127287758477422369839432874440913097721702155908864319618711911307371005705879611600162341943518863343337810015811030788107404897397 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 15002624903364612794981767969477565946476376430362620581278770076738956129582494015491152139923023845350025360601485833165805331265055398746724129036002243117056) * (7153809024507814786425479874361784909475506034070310869826684034699895920554396636720253057443153307604801826763861576636221566803481768964159073369980928000000000000000000000 : Int) = (27611499603683388276803964741108749961454514522812314268389372704987012823672690988306354887155890094970223012951369455210794296226744424996276345554706370131205710192583028231 : Int) * 15002624903364612794981767969477565946476376430362620581278770076738956129582494015491152139923023845350025360601485833165805331265055398746724129036002243117056 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G038082F04LogY * q11EdgeS002G038082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G038082F04LogY) * q11EdgeS002G038082F04LogP6) / ((1 : Rat) - (q11EdgeS002G038082F04LogY ^ 2))))) + ((q11EdgeS002G038082F04LogK : Rat) * L2.lo)) = N3.frac (27611499603683388276803964741108749961454514522812314268389372704987012823672690988306354887155890094970223012951369455210794296226744424996276345554706370131205710192583028231) (7153809024507814786425479874361784909475506034070310869826684034699895920554396636720253057443153307604801826763861576636221566803481768964159073369980928000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (4393735748128700605398633817691134691961905630309012212204880550000044363929975602181196114715801474788309224358984392655271144057770696415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2273124985358274665906328480223873628253996428842821300193753041930144868118559699316841233321670279598488691000225126237243232009856878597988504399394279260160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (10716160645260437710701262835341118533197411735973300415199121483384968663987495725350822957087874175250018114715347023689860950903610999104802949311430173655040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1314566470950292271204715729474508656249868538626065728258572790914010165329252221821939834092052473631843785708937949768900516441179478296 : Int) * 2273124985358274665906328480223873628253996428842821300193753041930144868118559699316841233321670279598488691000225126237243232009856878597988504399394279260160 + (79319731668532795219764092048545329990111559998709703315796633377618175811470617542371858793360636232268022448971272984223486224466037496662591371561 : Int) * 4393735748128700605398633817691134691961905630309012212204880550000044363929975602181196114715801474788309224358984392655271144057770696415) * (10716160645260437710701262835341118533197411735973300415199121483384968663987495725350822957087874175250018114715347023689860950903610999104802949311430173655040 : Int) = (-3206179499059124525564778264447429816740445724264257344612817867109418996660217427790928399820044621166799438095874604012212899965419851323470954165829427709137 : Int) * 4393735748128700605398633817691134691961905630309012212204880550000044363929975602181196114715801474788309224358984392655271144057770696415 * 2273124985358274665906328480223873628253996428842821300193753041930144868118559699316841233321670279598488691000225126237243232009856878597988504399394279260160 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G038082F04LogY * q11EdgeS002G038082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G038082F04LogY) * q11EdgeS002G038082F04LogP6) / ((1 : Rat) - (q11EdgeS002G038082F04LogY ^ 2))))) = N3.frac (-3206179499059124525564778264447429816740445724264257344612817867109418996660217427790928399820044621166799438095874604012212899965419851323470954165829427709137) (10716160645260437710701262835341118533197411735973300415199121483384968663987495725350822957087874175250018114715347023689860950903610999104802949311430173655040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (10716160645260437710701262835341118533197411735973300415199121483384968663987495725350822957087874175250018114715347023689860950903610999104802949311430173655040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (815197424055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (75013124516823063974908839847387829732381882151813102906393850383694780647912470077455760699615119226750126803007429165829026656325276993733620645180011215585280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-3206179499059124525564778264447429816740445724264257344612817867109418996660217427790928399820044621166799438095874604012212899965419851323470954165829427709137 : Int) * 815197424055 + (1 : Int) * 10716160645260437710701262835341118533197411735973300415199121483384968663987495725350822957087874175250018114715347023689860950903610999104802949311430173655040) * (75013124516823063974908839847387829732381882151813102906393850383694780647912470077455760699615119226750126803007429165829026656325276993733620645180011215585280 : Int) = (-22443256493321853325725969970206568554854431674970496665574221045016903434763575500527796665124422581383027348439256412841875387001013703751351893480862950580663 : Int) * 10716160645260437710701262835341118533197411735973300415199121483384968663987495725350822957087874175250018114715347023689860950903610999104802949311430173655040 * 815197424055 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G038082F04LogY * q11EdgeS002G038082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G038082F04LogY) * q11EdgeS002G038082F04LogP6) / ((1 : Rat) - (q11EdgeS002G038082F04LogY ^ 2))))) + ((q11EdgeS002G038082F04LogUp - q11EdgeS002G038082F04LogDown) / q11EdgeS002G038082F04LogDown)) = N3.frac (-22443256493321853325725969970206568554854431674970496665574221045016903434763575500527796665124422581383027348439256412841875387001013703751351893480862950580663) (75013124516823063974908839847387829732381882151813102906393850383694780647912470077455760699615119226750126803007429165829026656325276993733620645180011215585280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G038082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (75013124516823063974908839847387829732381882151813102906393850383694780647912470077455760699615119226750126803007429165829026656325276993733620645180011215585280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (7153809024507814786425479874361784909475506034070310869826684034699895920554396636720253057443153307604801826763861576636221566803481768964159073369980928000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-22443256493321853325725969970206568554854431674970496665574221045016903434763575500527796665124422581383027348439256412841875387001013703751351893480862950580663 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 75013124516823063974908839847387829732381882151813102906393850383694780647912470077455760699615119226750126803007429165829026656325276993733620645180011215585280) * (7153809024507814786425479874361784909475506034070310869826684034699895920554396636720253057443153307604801826763861576636221566803481768964159073369980928000000000000000000000 : Int) = (27611499604191422090642992251993112050743429509738487925332182356981955103699995561352841891941418971047026723293704775896774109853388552014506537777075157502719432027822445049 : Int) * 75013124516823063974908839847387829732381882151813102906393850383694780647912470077455760699615119226750126803007429165829026656325276993733620645180011215585280 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G038082F04LogY * q11EdgeS002G038082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G038082F04LogY) * q11EdgeS002G038082F04LogP6) / ((1 : Rat) - (q11EdgeS002G038082F04LogY ^ 2))))) + ((q11EdgeS002G038082F04LogUp - q11EdgeS002G038082F04LogDown) / q11EdgeS002G038082F04LogDown)) + ((q11EdgeS002G038082F04LogK : Rat) * L2.hi)) = N3.frac (27611499604191422090642992251993112050743429509738487925332182356981955103699995561352841891941418971047026723293704775896774109853388552014506537777075157502719432027822445049) (7153809024507814786425479874361784909475506034070310869826684034699895920554396636720253057443153307604801826763861576636221566803481768964159073369980928000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (7153809024507814786425479874361784909475506034070310869826684034699895920554396636720253057443153307604801826763861576636221566803481768964159073369980928000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4243776255499 : Int) * 7153809024507814786425479874361784909475506034070310869826684034699895920554396636720253057443153307604801826763861576636221566803481768964159073369980928000000000000000000000 ≤ (27611499603683388276803964741108749961454514522812314268389372704987012823672690988306354887155890094970223012951369455210794296226744424996276345554706370131205710192583028231 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1572973760015539123751557599422838236115765734506928749285010760783588069051518850094218584762718323999997036359976989177353222357323116136593019793214035353079812298171744256 rfl
  have hInt115 : (27611499603683388276803964741108749961454514522812314268389372704987012823672690988306354887155890094970223012951369455210794296226744424996276345554706370131205710192583028231 : Int) * 1099511627776 < ((4243776255499 : Int)+1) * 7153809024507814786425479874361784909475506034070310869826684034699895920554396636720253057443153307604801826763861576636221566803481768964159073369980928000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5580835264492275662673922274938946673359740299563382120541673273916307851502877786626034472680434983604804790403884587458868344446158652827566053576766892646920187701828255743 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G038082F04LogY * q11EdgeS002G038082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G038082F04LogY) * q11EdgeS002G038082F04LogP6) / ((1 : Rat) - (q11EdgeS002G038082F04LogY ^ 2))))) + ((q11EdgeS002G038082F04LogK : Rat) * L2.lo))) = N3.frac (4243776255499) 1099511627776 := root129_rdn_cert (4243776255499 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (7153809024507814786425479874361784909475506034070310869826684034699895920554396636720253057443153307604801826763861576636221566803481768964159073369980928000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4243776255578 : Int)-1) * 7153809024507814786425479874361784909475506034070310869826684034699895920554396636720253057443153307604801826763861576636221566803481768964159073369980928000000000000000000000 < (27611499604191422090642992251993112050743429509738487925332182356981955103699995561352841891941418971047026723293704775896774109853388552014506537777075157502719432027822445049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2164955467804479911874645496642786925105251361461925106686728086178171101880203136082036408454992684562969201439403833660661033770525014018265658362986399537245076534302081023 rfl
  have hInt119 : (27611499604191422090642992251993112050743429509738487925332182356981955103699995561352841891941418971047026723293704775896774109853388552014506537777075157502719432027822445049 : Int) * 1099511627776 ≤ (4243776255578 : Int) * 7153809024507814786425479874361784909475506034070310869826684034699895920554396636720253057443153307604801826763861576636221566803481768964159073369980928000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4988853556703334874550834377718997984370254672608385763139955948521724818674193500638216648988160623041832625324457742975560533032956754945893415006994528462754923465697918976 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G038082F04LogY * q11EdgeS002G038082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G038082F04LogY) * q11EdgeS002G038082F04LogP6) / ((1 : Rat) - (q11EdgeS002G038082F04LogY ^ 2))))) + ((q11EdgeS002G038082F04LogUp - q11EdgeS002G038082F04LogDown) / q11EdgeS002G038082F04LogDown)) + ((q11EdgeS002G038082F04LogK : Rat) * L2.hi))) = N3.frac (4243776255578) 1099511627776 := root129_rup_cert (4243776255578 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G038082F04LogPositive.lo = N3.frac (4243776255499) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G038082F04LogPositive.hi = N3.frac (2121888127789) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4243776255499 : Int) * 1099511627776 = (4243776255499 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G038082F04LogY * q11EdgeS002G038082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G038082F04LogY) * q11EdgeS002G038082F04LogP6) / ((1 : Rat) - (q11EdgeS002G038082F04LogY ^ 2))))) + ((q11EdgeS002G038082F04LogK : Rat) * L2.lo))) = q11EdgeS002G038082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4243776255578 : Int) * 549755813888 = (2121888127789 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G038082F04LogY * q11EdgeS002G038082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G038082F04LogY) * q11EdgeS002G038082F04LogP6) / ((1 : Rat) - (q11EdgeS002G038082F04LogY ^ 2))))) + ((q11EdgeS002G038082F04LogUp - q11EdgeS002G038082F04LogDown) / q11EdgeS002G038082F04LogDown)) + ((q11EdgeS002G038082F04LogK : Rat) * L2.hi))) = q11EdgeS002G038082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G038082F04LogValue : QI := ⟨((4243776255499 : Rat) / 1099511627776), ((2121888127789 : Rat) / 549755813888)⟩
theorem q11EdgeS002G038082F04LogValue_exact : logI q11EdgeS002G038082F04LogArgument = q11EdgeS002G038082F04LogValue := by
  refine q11LogI082_exact q11EdgeS002G038082F04LogArgument q11EdgeS002G038082F04LogK q11EdgeS002G038082F04LogPositive q11EdgeS002G038082F04LogValue q11EdgeS002G038082F04LogK_exact q11EdgeS002G038082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082F04LogArgument = N3.frac (75378591894609359922557973443837270110639481) (1588565309224051698690396527212512025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1588565309224051698690396527212512025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1588565309224051698690396527212512024999999 rfl
  have hInt7 : (0 : Int) * 1588565309224051698690396527212512025000000 < (75378591894609359922557973443837270110639481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75378591894609359922557973443837270110639480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G038082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G038082F04LogPositive.lo = N3.frac (4243776255499) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G038082F04LogPositive.hi = N3.frac (2121888127789) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G038082F04LogValue.lo = N3.frac (4243776255499) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G038082F04LogValue.hi = N3.frac (2121888127789) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4243776255499 : Int) * 1099511627776 = (4243776255499 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G038082F04LogPositive.lo = q11EdgeS002G038082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2121888127789 : Int) * 549755813888 = (2121888127789 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G038082F04LogPositive.hi = q11EdgeS002G038082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G038082F04AtanMagnitude : Rat := ((8678163977774451208309 : Rat) / 260886698525000000000)
def q11EdgeS002G038082F04AtanReduced : Rat := ((260886698525000000000 : Rat) / 8678163977774451208309)
def q11EdgeS002G038082F04AtanRatio : Rat := ((260886698525000000000 : Rat) / 8678163977774451208309)
def q11EdgeS002G038082F04AtanDown : Rat := ((33053991523 : Rat) / 1099511627776)
def q11EdgeS002G038082F04AtanUp : Rat := ((8263497881 : Rat) / 274877906944)
def q11EdgeS002G038082F04AtanIndex : Nat := 0
theorem q11EdgeS002G038082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G038082F04AtanArgument = q11EdgeS002G038082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G038082F04AtanArgument = N3.frac (8678163977774451208309) (260886698525000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (260886698525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260886698524999999999 rfl
  have hInt5 : (0 : Int) * 260886698525000000000 ≤ (8678163977774451208309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8678163977774451208309 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G038082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G038082F04AtanMagnitude = N3.frac (8678163977774451208309) (260886698525000000000) := rfl
  have hInt8 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8678163977774451208309 : Int) * 260886698525000000000 = (8678163977774451208309 : Int) * 260886698525000000000 := rfl
  have hBridge11 : q11EdgeS002G038082F04AtanArgument = q11EdgeS002G038082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G038082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G038082F04AtanMagnitude = q11EdgeS002G038082F04AtanReduced := by
  have hBridge1 : q11EdgeS002G038082F04AtanMagnitude = N3.frac (8678163977774451208309) (260886698525000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (260886698525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260886698524999999999 rfl
  have hInt5 : (1 : Int) * 260886698525000000000 < (8678163977774451208309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8417277279249451208308 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G038082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8678163977774451208309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8678163977774451208309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 260886698525000000000 * (8678163977774451208309 : Int) = (260886698525000000000 : Int) * 1 * (8678163977774451208309 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G038082F04AtanMagnitude) = N3.frac (260886698525000000000) (8678163977774451208309) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G038082F04AtanReduced = N3.frac (260886698525000000000) (8678163977774451208309) := rfl
  have hInt14 : (8678163977774451208309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8678163977774451208309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (260886698525000000000 : Int) * 8678163977774451208309 = (260886698525000000000 : Int) * 8678163977774451208309 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G038082F04AtanMagnitude) = q11EdgeS002G038082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G038082F04AtanIndex_exact : atIdx q11EdgeS002G038082F04AtanReduced = q11EdgeS002G038082F04AtanIndex := by
  have hBridge1 : q11EdgeS002G038082F04AtanReduced = N3.frac (260886698525000000000) (8678163977774451208309) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8678163977774451208309 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8678163977774451208308 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (260886698525000000000 : Int) * 8 < (1 : Int) * 8678163977774451208309 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6591070389574451208308 rfl
  have hBridge13 : q11EdgeS002G038082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G038082F04AtanIndex]
theorem q11EdgeS002G038082F04AtanRatio_exact : (q11EdgeS002G038082F04AtanReduced - (q11EdgeS002G038082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G038082F04AtanReduced * ((q11EdgeS002G038082F04AtanIndex : Rat) / 4)) = q11EdgeS002G038082F04AtanRatio := by
  have hBridge1 : q11EdgeS002G038082F04AtanReduced = N3.frac (260886698525000000000) (8678163977774451208309) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G038082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G038082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G038082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G038082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8678163977774451208309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8678163977774451208309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((260886698525000000000 : Int) * 1 - (0 : Int) * 8678163977774451208309) * (8678163977774451208309 : Int) = (260886698525000000000 : Int) * 8678163977774451208309 * 1 := rfl
  have hBridge16 : (q11EdgeS002G038082F04AtanReduced - ((q11EdgeS002G038082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (260886698525000000000) (8678163977774451208309) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8678163977774451208309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (260886698525000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8678163977774451208309 * 1 := rfl
  have hBridge22 : (q11EdgeS002G038082F04AtanReduced * ((q11EdgeS002G038082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G038082F04AtanReduced * ((q11EdgeS002G038082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8678163977774451208309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8678163977774451208309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (260886698525000000000 : Int) * 1 * (8678163977774451208309 : Int) = (260886698525000000000 : Int) * 8678163977774451208309 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G038082F04AtanReduced - ((q11EdgeS002G038082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G038082F04AtanReduced * ((q11EdgeS002G038082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (260886698525000000000) (8678163977774451208309) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G038082F04AtanRatio = N3.frac (260886698525000000000) (8678163977774451208309) := rfl
  have hInt35 : (8678163977774451208309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8678163977774451208309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (260886698525000000000 : Int) * 8678163977774451208309 = (260886698525000000000 : Int) * 8678163977774451208309 := rfl
  have hBridge38 : ((q11EdgeS002G038082F04AtanReduced - ((q11EdgeS002G038082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G038082F04AtanReduced * ((q11EdgeS002G038082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G038082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G038082F04AtanDown_exact : rdn q11EdgeS002G038082F04AtanRatio = q11EdgeS002G038082F04AtanDown := by
  have hBridge1 : q11EdgeS002G038082F04AtanRatio = N3.frac (260886698525000000000) (8678163977774451208309) := rfl
  have hInt2 : 0 < (8678163977774451208309 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (33053991523 : Int) * 8678163977774451208309 ≤ (260886698525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3768657584977206835393 rfl
  have hInt4 : (260886698525000000000 : Int) * 1099511627776 < ((33053991523 : Int)+1) * 8678163977774451208309 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4909506392797244372915 rfl
  have hBridge5 : (rdn q11EdgeS002G038082F04AtanRatio) = N3.frac (33053991523) 1099511627776 := root129_rdn_cert (33053991523 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G038082F04AtanDown = N3.frac (33053991523) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (33053991523 : Int) * 1099511627776 = (33053991523 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G038082F04AtanRatio) = q11EdgeS002G038082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G038082F04AtanUp_exact : rup q11EdgeS002G038082F04AtanRatio = q11EdgeS002G038082F04AtanUp := by
  have hBridge1 : q11EdgeS002G038082F04AtanRatio = N3.frac (260886698525000000000) (8678163977774451208309) := rfl
  have hInt2 : 0 < (8678163977774451208309 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((33053991524 : Int)-1) * 8678163977774451208309 < (260886698525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3768657584977206835392 rfl
  have hInt4 : (260886698525000000000 : Int) * 1099511627776 ≤ (33053991524 : Int) * 8678163977774451208309 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4909506392797244372916 rfl
  have hBridge5 : (rup q11EdgeS002G038082F04AtanRatio) = N3.frac (33053991524) 1099511627776 := root129_rup_cert (33053991524 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G038082F04AtanUp = N3.frac (8263497881) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (33053991524 : Int) * 274877906944 = (8263497881 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G038082F04AtanRatio) = q11EdgeS002G038082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G038082F04AtanH0 : Rat := ((1277828836568703433518148174366098126219451734727216718278899410963363775721140554905320660214544486814421383210628868653579 : Rat) / (495 * 2 ^ 400))
def q11EdgeS002G038082F04AtanH1 : Rat := ((352246874839990787649873258268089790032928548218639016842181974059489238502672834794629886063242829 : Rat) / (495 * 2 ^ 320))
def q11EdgeS002G038082F04AtanH2 : Rat := ((174805023035920005426057464469079754117803894229000760755507865717855020059 : Rat) / (495 * 2 ^ 240))
def q11EdgeS002G038082F04AtanH3 : Rat := ((144587033259813972270789930576418793534552802335599 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G038082F04AtanH4 : Rat := ((13288350918560497919032175 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G038082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G038082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G038082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G038082F04AtanP1 : Rat := ((1092566355602555859529 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G038082F04AtanP2 : Rat := ((1193701241394650543622056657442731980101841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G038082F04AtanP3 : Rat := ((1304197814988800138473306912840464758889943033523795928710292889 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G038082F04AtanP4 : Rat := ((1424922653707129768521696385504586946815942635939499892073621070215970935160731589281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G038082F04AtanP5 : Rat := ((1556822550776321503072586754234554969516162225748305522364652848247885905525931080133155791302675158108649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G038082F04AtanP6 : Rat := ((1700931940621560555137294060000076264266632026704122835189491712494291569800043771663596830338353562843462904395627972163966321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G038082F04AtanH6_exact : hsum (-q11EdgeS002G038082F04AtanDown ^ 2) 6 0 = q11EdgeS002G038082F04AtanH6 := by
  have hBridge1 : q11EdgeS002G038082F04AtanDown = N3.frac (33053991523) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33053991523 : Int) * (33053991523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1092566355602555859529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082F04AtanDown * q11EdgeS002G038082F04AtanDown) = N3.frac (1092566355602555859529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F04AtanDown ^ 2) = (q11EdgeS002G038082F04AtanDown * q11EdgeS002G038082F04AtanDown) := pow_two q11EdgeS002G038082F04AtanDown
  have hBridge8 : (q11EdgeS002G038082F04AtanDown ^ 2) = N3.frac (1092566355602555859529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082F04AtanDown ^ 2)) = N3.frac (-1092566355602555859529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1092566355602555859529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G038082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G038082F04AtanH5_exact : hsum (-q11EdgeS002G038082F04AtanDown ^ 2) 5 1 = q11EdgeS002G038082F04AtanH5 := by
  have hBridge1 : q11EdgeS002G038082F04AtanDown = N3.frac (33053991523) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33053991523 : Int) * (33053991523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1092566355602555859529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082F04AtanDown * q11EdgeS002G038082F04AtanDown) = N3.frac (1092566355602555859529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F04AtanDown ^ 2) = (q11EdgeS002G038082F04AtanDown * q11EdgeS002G038082F04AtanDown) := pow_two q11EdgeS002G038082F04AtanDown
  have hBridge8 : (q11EdgeS002G038082F04AtanDown ^ 2) = N3.frac (1092566355602555859529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082F04AtanDown ^ 2)) = N3.frac (-1092566355602555859529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1092566355602555859529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1092566355602555859529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G038082F04AtanDown ^ 2)) * q11EdgeS002G038082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G038082F04AtanDown ^ 2)) * q11EdgeS002G038082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G038082F04AtanDown ^ 2)) * q11EdgeS002G038082F04AtanH6)) = q11EdgeS002G038082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082F04AtanDown ^ 2) 5 0 q11EdgeS002G038082F04AtanH6 q11EdgeS002G038082F04AtanH5 q11EdgeS002G038082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_121fb2b91d47acda : q11EdgeS002G038082F04AtanH4 = N3.frac (13288350918560497919032175) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G038082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F04AtanH4_exact : hsum (-q11EdgeS002G038082F04AtanDown ^ 2) 4 2 = q11EdgeS002G038082F04AtanH4 := by
  have hBridge1 : q11EdgeS002G038082F04AtanDown = N3.frac (33053991523) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33053991523 : Int) * (33053991523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1092566355602555859529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082F04AtanDown * q11EdgeS002G038082F04AtanDown) = N3.frac (1092566355602555859529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F04AtanDown ^ 2) = (q11EdgeS002G038082F04AtanDown * q11EdgeS002G038082F04AtanDown) := pow_two q11EdgeS002G038082F04AtanDown
  have hBridge8 : (q11EdgeS002G038082F04AtanDown ^ 2) = N3.frac (1092566355602555859529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082F04AtanDown ^ 2)) = N3.frac (-1092566355602555859529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1092566355602555859529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082F04AtanH4 = N3.frac (13288350918560497919032175) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_121fb2b91d47acda
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1092566355602555859529 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1092566355602555859529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G038082F04AtanDown ^ 2)) * q11EdgeS002G038082F04AtanH5) = N3.frac (-1092566355602555859529) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1092566355602555859529 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13288350918560497919032175 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G038082F04AtanDown ^ 2)) * q11EdgeS002G038082F04AtanH5)) = N3.frac (13288350918560497919032175) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13288350918560497919032175 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13288350918560497919032175 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G038082F04AtanDown ^ 2)) * q11EdgeS002G038082F04AtanH5)) = q11EdgeS002G038082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082F04AtanDown ^ 2) 4 1 q11EdgeS002G038082F04AtanH5 q11EdgeS002G038082F04AtanH4 q11EdgeS002G038082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_642a094499b522ad : q11EdgeS002G038082F04AtanH3 = N3.frac (144587033259813972270789930576418793534552802335599) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G038082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F04AtanH3_exact : hsum (-q11EdgeS002G038082F04AtanDown ^ 2) 3 3 = q11EdgeS002G038082F04AtanH3 := by
  have hBridge1 : q11EdgeS002G038082F04AtanDown = N3.frac (33053991523) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33053991523 : Int) * (33053991523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1092566355602555859529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082F04AtanDown * q11EdgeS002G038082F04AtanDown) = N3.frac (1092566355602555859529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F04AtanDown ^ 2) = (q11EdgeS002G038082F04AtanDown * q11EdgeS002G038082F04AtanDown) := pow_two q11EdgeS002G038082F04AtanDown
  have hBridge8 : (q11EdgeS002G038082F04AtanDown ^ 2) = N3.frac (1092566355602555859529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082F04AtanDown ^ 2)) = N3.frac (-1092566355602555859529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1092566355602555859529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082F04AtanH3 = N3.frac (144587033259813972270789930576418793534552802335599) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_642a094499b522ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082F04AtanH4 = N3.frac (13288350918560497919032175) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_121fb2b91d47acda
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1092566355602555859529 : Int) * (13288350918560497919032175 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-14518405135059518767838266070460773054931345575 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082F04AtanDown ^ 2)) * q11EdgeS002G038082F04AtanH4) = N3.frac (-14518405135059518767838266070460773054931345575) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-14518405135059518767838266070460773054931345575 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144587033259813972270789930576418793534552802335599 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G038082F04AtanDown ^ 2)) * q11EdgeS002G038082F04AtanH4)) = N3.frac (144587033259813972270789930576418793534552802335599) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144587033259813972270789930576418793534552802335599 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144587033259813972270789930576418793534552802335599 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G038082F04AtanDown ^ 2)) * q11EdgeS002G038082F04AtanH4)) = q11EdgeS002G038082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082F04AtanDown ^ 2) 3 2 q11EdgeS002G038082F04AtanH4 q11EdgeS002G038082F04AtanH3 q11EdgeS002G038082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ccd770d1aa5e1319 : q11EdgeS002G038082F04AtanH2 = N3.frac (174805023035920005426057464469079754117803894229000760755507865717855020059) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G038082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F04AtanH2_exact : hsum (-q11EdgeS002G038082F04AtanDown ^ 2) 2 4 = q11EdgeS002G038082F04AtanH2 := by
  have hBridge1 : q11EdgeS002G038082F04AtanDown = N3.frac (33053991523) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33053991523 : Int) * (33053991523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1092566355602555859529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082F04AtanDown * q11EdgeS002G038082F04AtanDown) = N3.frac (1092566355602555859529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F04AtanDown ^ 2) = (q11EdgeS002G038082F04AtanDown * q11EdgeS002G038082F04AtanDown) := pow_two q11EdgeS002G038082F04AtanDown
  have hBridge8 : (q11EdgeS002G038082F04AtanDown ^ 2) = N3.frac (1092566355602555859529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082F04AtanDown ^ 2)) = N3.frac (-1092566355602555859529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1092566355602555859529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082F04AtanH2 = N3.frac (174805023035920005426057464469079754117803894229000760755507865717855020059) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ccd770d1aa5e1319
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082F04AtanH3 = N3.frac (144587033259813972270789930576418793534552802335599) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_642a094499b522ad
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1092566355602555859529 : Int) * (144587033259813972270789930576418793534552802335599 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-22567275428008640537797620893835789823402312337103219706229642022867553 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082F04AtanDown ^ 2)) * q11EdgeS002G038082F04AtanH3) = N3.frac (-22567275428008640537797620893835789823402312337103219706229642022867553) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-22567275428008640537797620893835789823402312337103219706229642022867553 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174805023035920005426057464469079754117803894229000760755507865717855020059 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G038082F04AtanDown ^ 2)) * q11EdgeS002G038082F04AtanH3)) = N3.frac (174805023035920005426057464469079754117803894229000760755507865717855020059) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174805023035920005426057464469079754117803894229000760755507865717855020059 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174805023035920005426057464469079754117803894229000760755507865717855020059 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G038082F04AtanDown ^ 2)) * q11EdgeS002G038082F04AtanH3)) = q11EdgeS002G038082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082F04AtanDown ^ 2) 2 3 q11EdgeS002G038082F04AtanH3 q11EdgeS002G038082F04AtanH2 q11EdgeS002G038082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_aad751084cf79c16 : q11EdgeS002G038082F04AtanH1 = N3.frac (352246874839990787649873258268089790032928548218639016842181974059489238502672834794629886063242829) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G038082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F04AtanH1_exact : hsum (-q11EdgeS002G038082F04AtanDown ^ 2) 1 5 = q11EdgeS002G038082F04AtanH1 := by
  have hBridge1 : q11EdgeS002G038082F04AtanDown = N3.frac (33053991523) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33053991523 : Int) * (33053991523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1092566355602555859529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082F04AtanDown * q11EdgeS002G038082F04AtanDown) = N3.frac (1092566355602555859529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F04AtanDown ^ 2) = (q11EdgeS002G038082F04AtanDown * q11EdgeS002G038082F04AtanDown) := pow_two q11EdgeS002G038082F04AtanDown
  have hBridge8 : (q11EdgeS002G038082F04AtanDown ^ 2) = N3.frac (1092566355602555859529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082F04AtanDown ^ 2)) = N3.frac (-1092566355602555859529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1092566355602555859529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082F04AtanH1 = N3.frac (352246874839990787649873258268089790032928548218639016842181974059489238502672834794629886063242829) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_aad751084cf79c16
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082F04AtanH2 = N3.frac (174805023035920005426057464469079754117803894229000760755507865717855020059) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ccd770d1aa5e1319
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-1092566355602555859529 : Int) * (174805023035920005426057464469079754117803894229000760755507865717855020059 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-190986086959375945305323249886308876517697970208690199079891231177016251132855959158858281292211 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082F04AtanDown ^ 2)) * q11EdgeS002G038082F04AtanH2) = N3.frac (-190986086959375945305323249886308876517697970208690199079891231177016251132855959158858281292211) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-190986086959375945305323249886308876517697970208690199079891231177016251132855959158858281292211 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (352246874839990787649873258268089790032928548218639016842181974059489238502672834794629886063242829 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G038082F04AtanDown ^ 2)) * q11EdgeS002G038082F04AtanH2)) = N3.frac (352246874839990787649873258268089790032928548218639016842181974059489238502672834794629886063242829) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (352246874839990787649873258268089790032928548218639016842181974059489238502672834794629886063242829 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (352246874839990787649873258268089790032928548218639016842181974059489238502672834794629886063242829 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G038082F04AtanDown ^ 2)) * q11EdgeS002G038082F04AtanH2)) = q11EdgeS002G038082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082F04AtanDown ^ 2) 1 4 q11EdgeS002G038082F04AtanH2 q11EdgeS002G038082F04AtanH1 q11EdgeS002G038082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_72a696d9368c141b : q11EdgeS002G038082F04AtanH0 = N3.frac (1277828836568703433518148174366098126219451734727216718278899410963363775721140554905320660214544486814421383210628868653579) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G038082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F04AtanH0_exact : hsum (-q11EdgeS002G038082F04AtanDown ^ 2) 0 6 = q11EdgeS002G038082F04AtanH0 := by
  have hBridge1 : q11EdgeS002G038082F04AtanDown = N3.frac (33053991523) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33053991523 : Int) * (33053991523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1092566355602555859529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082F04AtanDown * q11EdgeS002G038082F04AtanDown) = N3.frac (1092566355602555859529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F04AtanDown ^ 2) = (q11EdgeS002G038082F04AtanDown * q11EdgeS002G038082F04AtanDown) := pow_two q11EdgeS002G038082F04AtanDown
  have hBridge8 : (q11EdgeS002G038082F04AtanDown ^ 2) = N3.frac (1092566355602555859529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082F04AtanDown ^ 2)) = N3.frac (-1092566355602555859529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1092566355602555859529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082F04AtanH0 = N3.frac (1277828836568703433518148174366098126219451734727216718278899410963363775721140554905320660214544486814421383210628868653579) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_72a696d9368c141b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082F04AtanH1 = N3.frac (352246874839990787649873258268089790032928548218639016842181974059489238502672834794629886063242829) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_aad751084cf79c16
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-1092566355602555859529 : Int) * (352246874839990787649873258268089790032928548218639016842181974059489238502672834794629886063242829 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-384853084316318361531815775392751573752632723248920572276970524256797177195836436353789659123739746350686915881140567541 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082F04AtanDown ^ 2)) * q11EdgeS002G038082F04AtanH1) = N3.frac (-384853084316318361531815775392751573752632723248920572276970524256797177195836436353789659123739746350686915881140567541) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-384853084316318361531815775392751573752632723248920572276970524256797177195836436353789659123739746350686915881140567541 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1277828836568703433518148174366098126219451734727216718278899410963363775721140554905320660214544486814421383210628868653579 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G038082F04AtanDown ^ 2)) * q11EdgeS002G038082F04AtanH1)) = N3.frac (1277828836568703433518148174366098126219451734727216718278899410963363775721140554905320660214544486814421383210628868653579) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1277828836568703433518148174366098126219451734727216718278899410963363775721140554905320660214544486814421383210628868653579 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1277828836568703433518148174366098126219451734727216718278899410963363775721140554905320660214544486814421383210628868653579 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G038082F04AtanDown ^ 2)) * q11EdgeS002G038082F04AtanH1)) = q11EdgeS002G038082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082F04AtanDown ^ 2) 0 5 q11EdgeS002G038082F04AtanH1 q11EdgeS002G038082F04AtanH0 q11EdgeS002G038082F04AtanH1_exact hBridge33
theorem q11EdgeS002G038082F04AtanP0_exact : (q11EdgeS002G038082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G038082F04AtanP0 := by
  have hBridge1 : q11EdgeS002G038082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G038082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5ae5c4ee061e9d30 : q11EdgeS002G038082F04AtanP1 = N3.frac (1092566355602555859529) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G038082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F04AtanP1_exact : (q11EdgeS002G038082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G038082F04AtanP1 := by
  have hBridge1 : q11EdgeS002G038082F04AtanP1 = N3.frac (1092566355602555859529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5ae5c4ee061e9d30
  have hBridge2 : q11EdgeS002G038082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G038082F04AtanDown = N3.frac (33053991523) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33053991523 : Int) * (33053991523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1092566355602555859529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G038082F04AtanDown * q11EdgeS002G038082F04AtanDown) = N3.frac (1092566355602555859529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082F04AtanDown ^ 2) = (q11EdgeS002G038082F04AtanDown * q11EdgeS002G038082F04AtanDown) := pow_two q11EdgeS002G038082F04AtanDown
  have hBridge10 : (q11EdgeS002G038082F04AtanDown ^ 2) = N3.frac (1092566355602555859529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1092566355602555859529 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1092566355602555859529 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082F04AtanP0 * (q11EdgeS002G038082F04AtanDown ^ 2)) = N3.frac (1092566355602555859529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1092566355602555859529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1092566355602555859529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082F04AtanP0 * (q11EdgeS002G038082F04AtanDown ^ 2)) = q11EdgeS002G038082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082F04AtanDown ^ 2) 0 q11EdgeS002G038082F04AtanP0 q11EdgeS002G038082F04AtanP1 q11EdgeS002G038082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b98d34363a34ddaf : q11EdgeS002G038082F04AtanP2 = N3.frac (1193701241394650543622056657442731980101841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G038082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F04AtanP2_exact : (q11EdgeS002G038082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G038082F04AtanP2 := by
  have hBridge1 : q11EdgeS002G038082F04AtanP2 = N3.frac (1193701241394650543622056657442731980101841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b98d34363a34ddaf
  have hBridge2 : q11EdgeS002G038082F04AtanP1 = N3.frac (1092566355602555859529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5ae5c4ee061e9d30
  have hBridge3 : q11EdgeS002G038082F04AtanDown = N3.frac (33053991523) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33053991523 : Int) * (33053991523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1092566355602555859529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G038082F04AtanDown * q11EdgeS002G038082F04AtanDown) = N3.frac (1092566355602555859529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082F04AtanDown ^ 2) = (q11EdgeS002G038082F04AtanDown * q11EdgeS002G038082F04AtanDown) := pow_two q11EdgeS002G038082F04AtanDown
  have hBridge10 : (q11EdgeS002G038082F04AtanDown ^ 2) = N3.frac (1092566355602555859529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1092566355602555859529 : Int) * (1092566355602555859529 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1193701241394650543622056657442731980101841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082F04AtanP1 * (q11EdgeS002G038082F04AtanDown ^ 2)) = N3.frac (1193701241394650543622056657442731980101841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1193701241394650543622056657442731980101841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1193701241394650543622056657442731980101841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082F04AtanP1 * (q11EdgeS002G038082F04AtanDown ^ 2)) = q11EdgeS002G038082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082F04AtanDown ^ 2) 1 q11EdgeS002G038082F04AtanP1 q11EdgeS002G038082F04AtanP2 q11EdgeS002G038082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7dc7e70767a133a0 : q11EdgeS002G038082F04AtanP3 = N3.frac (1304197814988800138473306912840464758889943033523795928710292889) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G038082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F04AtanP3_exact : (q11EdgeS002G038082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G038082F04AtanP3 := by
  have hBridge1 : q11EdgeS002G038082F04AtanP3 = N3.frac (1304197814988800138473306912840464758889943033523795928710292889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7dc7e70767a133a0
  have hBridge2 : q11EdgeS002G038082F04AtanP2 = N3.frac (1193701241394650543622056657442731980101841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b98d34363a34ddaf
  have hBridge3 : q11EdgeS002G038082F04AtanDown = N3.frac (33053991523) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33053991523 : Int) * (33053991523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1092566355602555859529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G038082F04AtanDown * q11EdgeS002G038082F04AtanDown) = N3.frac (1092566355602555859529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082F04AtanDown ^ 2) = (q11EdgeS002G038082F04AtanDown * q11EdgeS002G038082F04AtanDown) := pow_two q11EdgeS002G038082F04AtanDown
  have hBridge10 : (q11EdgeS002G038082F04AtanDown ^ 2) = N3.frac (1092566355602555859529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1193701241394650543622056657442731980101841 : Int) * (1092566355602555859529 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1304197814988800138473306912840464758889943033523795928710292889 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082F04AtanP2 * (q11EdgeS002G038082F04AtanDown ^ 2)) = N3.frac (1304197814988800138473306912840464758889943033523795928710292889) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1304197814988800138473306912840464758889943033523795928710292889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1304197814988800138473306912840464758889943033523795928710292889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082F04AtanP2 * (q11EdgeS002G038082F04AtanDown ^ 2)) = q11EdgeS002G038082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082F04AtanDown ^ 2) 2 q11EdgeS002G038082F04AtanP2 q11EdgeS002G038082F04AtanP3 q11EdgeS002G038082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ff9aeb53a730f230 : q11EdgeS002G038082F04AtanP4 = N3.frac (1424922653707129768521696385504586946815942635939499892073621070215970935160731589281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G038082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F04AtanP4_exact : (q11EdgeS002G038082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G038082F04AtanP4 := by
  have hBridge1 : q11EdgeS002G038082F04AtanP4 = N3.frac (1424922653707129768521696385504586946815942635939499892073621070215970935160731589281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ff9aeb53a730f230
  have hBridge2 : q11EdgeS002G038082F04AtanP3 = N3.frac (1304197814988800138473306912840464758889943033523795928710292889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7dc7e70767a133a0
  have hBridge3 : q11EdgeS002G038082F04AtanDown = N3.frac (33053991523) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33053991523 : Int) * (33053991523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1092566355602555859529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G038082F04AtanDown * q11EdgeS002G038082F04AtanDown) = N3.frac (1092566355602555859529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082F04AtanDown ^ 2) = (q11EdgeS002G038082F04AtanDown * q11EdgeS002G038082F04AtanDown) := pow_two q11EdgeS002G038082F04AtanDown
  have hBridge10 : (q11EdgeS002G038082F04AtanDown ^ 2) = N3.frac (1092566355602555859529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1304197814988800138473306912840464758889943033523795928710292889 : Int) * (1092566355602555859529 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1424922653707129768521696385504586946815942635939499892073621070215970935160731589281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082F04AtanP3 * (q11EdgeS002G038082F04AtanDown ^ 2)) = N3.frac (1424922653707129768521696385504586946815942635939499892073621070215970935160731589281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1424922653707129768521696385504586946815942635939499892073621070215970935160731589281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1424922653707129768521696385504586946815942635939499892073621070215970935160731589281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082F04AtanP3 * (q11EdgeS002G038082F04AtanDown ^ 2)) = q11EdgeS002G038082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082F04AtanDown ^ 2) 3 q11EdgeS002G038082F04AtanP3 q11EdgeS002G038082F04AtanP4 q11EdgeS002G038082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_09d524ec2a4dcba2 : q11EdgeS002G038082F04AtanP5 = N3.frac (1556822550776321503072586754234554969516162225748305522364652848247885905525931080133155791302675158108649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G038082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F04AtanP5_exact : (q11EdgeS002G038082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G038082F04AtanP5 := by
  have hBridge1 : q11EdgeS002G038082F04AtanP5 = N3.frac (1556822550776321503072586754234554969516162225748305522364652848247885905525931080133155791302675158108649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_09d524ec2a4dcba2
  have hBridge2 : q11EdgeS002G038082F04AtanP4 = N3.frac (1424922653707129768521696385504586946815942635939499892073621070215970935160731589281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ff9aeb53a730f230
  have hBridge3 : q11EdgeS002G038082F04AtanDown = N3.frac (33053991523) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33053991523 : Int) * (33053991523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1092566355602555859529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G038082F04AtanDown * q11EdgeS002G038082F04AtanDown) = N3.frac (1092566355602555859529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082F04AtanDown ^ 2) = (q11EdgeS002G038082F04AtanDown * q11EdgeS002G038082F04AtanDown) := pow_two q11EdgeS002G038082F04AtanDown
  have hBridge10 : (q11EdgeS002G038082F04AtanDown ^ 2) = N3.frac (1092566355602555859529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1424922653707129768521696385504586946815942635939499892073621070215970935160731589281 : Int) * (1092566355602555859529 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1556822550776321503072586754234554969516162225748305522364652848247885905525931080133155791302675158108649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082F04AtanP4 * (q11EdgeS002G038082F04AtanDown ^ 2)) = N3.frac (1556822550776321503072586754234554969516162225748305522364652848247885905525931080133155791302675158108649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1556822550776321503072586754234554969516162225748305522364652848247885905525931080133155791302675158108649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1556822550776321503072586754234554969516162225748305522364652848247885905525931080133155791302675158108649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082F04AtanP4 * (q11EdgeS002G038082F04AtanDown ^ 2)) = q11EdgeS002G038082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082F04AtanDown ^ 2) 4 q11EdgeS002G038082F04AtanP4 q11EdgeS002G038082F04AtanP5 q11EdgeS002G038082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1a20bf923191792e : q11EdgeS002G038082F04AtanP6 = N3.frac (1700931940621560555137294060000076264266632026704122835189491712494291569800043771663596830338353562843462904395627972163966321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G038082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F04AtanP6_exact : (q11EdgeS002G038082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G038082F04AtanP6 := by
  have hBridge1 : q11EdgeS002G038082F04AtanP6 = N3.frac (1700931940621560555137294060000076264266632026704122835189491712494291569800043771663596830338353562843462904395627972163966321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1a20bf923191792e
  have hBridge2 : q11EdgeS002G038082F04AtanP5 = N3.frac (1556822550776321503072586754234554969516162225748305522364652848247885905525931080133155791302675158108649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_09d524ec2a4dcba2
  have hBridge3 : q11EdgeS002G038082F04AtanDown = N3.frac (33053991523) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33053991523 : Int) * (33053991523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1092566355602555859529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G038082F04AtanDown * q11EdgeS002G038082F04AtanDown) = N3.frac (1092566355602555859529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082F04AtanDown ^ 2) = (q11EdgeS002G038082F04AtanDown * q11EdgeS002G038082F04AtanDown) := pow_two q11EdgeS002G038082F04AtanDown
  have hBridge10 : (q11EdgeS002G038082F04AtanDown ^ 2) = N3.frac (1092566355602555859529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1556822550776321503072586754234554969516162225748305522364652848247885905525931080133155791302675158108649 : Int) * (1092566355602555859529 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1700931940621560555137294060000076264266632026704122835189491712494291569800043771663596830338353562843462904395627972163966321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082F04AtanP5 * (q11EdgeS002G038082F04AtanDown ^ 2)) = N3.frac (1700931940621560555137294060000076264266632026704122835189491712494291569800043771663596830338353562843462904395627972163966321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1700931940621560555137294060000076264266632026704122835189491712494291569800043771663596830338353562843462904395627972163966321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1700931940621560555137294060000076264266632026704122835189491712494291569800043771663596830338353562843462904395627972163966321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082F04AtanP5 * (q11EdgeS002G038082F04AtanDown ^ 2)) = q11EdgeS002G038082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082F04AtanDown ^ 2) 5 q11EdgeS002G038082F04AtanP5 q11EdgeS002G038082F04AtanP6 q11EdgeS002G038082F04AtanP5_exact hBridge19
def q11EdgeS002G038082F04AtanSeries : QI := ⟨((663803596917631362815684776138827594797520970283264042730127879718575748298839155185031586056616241652923224985659989460593034965978440485223892968849171018211 : Rat) / (6435 * 2 ^ 520)), ((663803596937719814792628550194808124892373894501553038254415504268568425299297565636167193888810810963398298285390147571483910495990114174587841597782730214941 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS002G038082F04AtanShifted : QI := ⟨((663803596917631362815684776138827594797520970283264042730127879718575748298839155185031586056616241652923224985659989460593034965978440485223892968849171018211 : Rat) / (6435 * 2 ^ 520)), ((663803596937719814792628550194808124892373894501553038254415504268568425299297565636167193888810810963398298285390147571483910495990114174587841597782730214941 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS002G038082F04AtanPositive : QI := ⟨((649092464839548115280382853011982028551062862291346868667211488668852351252879263309489783000760473845294266583517665945441703046600095524144520233366836344030656629100656151 : Rat) / (122737884521484375 * 2 ^ 520)), ((649092464839931272096624712570341779563571717220765640580875537148715481875248873930957049728114606708319869906860395671548120319921669201074683590355342674598298548811450857 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS002G038082F04AtanValue : QI := ⟨((847032393385 : Rat) / 549755813888), ((423516196693 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_51b32be713209792 : q11EdgeS002G038082F04AtanSeries.lo = N3.frac (663803596917631362815684776138827594797520970283264042730127879718575748298839155185031586056616241652923224985659989460593034965978440485223892968849171018211) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G038082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7c4a64e5d0198143 : q11EdgeS002G038082F04AtanSeries.hi = N3.frac (663803596937719814792628550194808124892373894501553038254415504268568425299297565636167193888810810963398298285390147571483910495990114174587841597782730214941) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G038082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F04AtanSeries_exact : atser q11EdgeS002G038082F04AtanRatio = q11EdgeS002G038082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G038082F04AtanRatio q11EdgeS002G038082F04AtanDown q11EdgeS002G038082F04AtanUp q11EdgeS002G038082F04AtanH0 q11EdgeS002G038082F04AtanP6 q11EdgeS002G038082F04AtanSeries
    q11EdgeS002G038082F04AtanDown_exact q11EdgeS002G038082F04AtanUp_exact q11EdgeS002G038082F04AtanH0_exact q11EdgeS002G038082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082F04AtanDown = N3.frac (33053991523) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G038082F04AtanUp = N3.frac (8263497881) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G038082F04AtanH0 = N3.frac (1277828836568703433518148174366098126219451734727216718278899410963363775721140554905320660214544486814421383210628868653579) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_72a696d9368c141b
  have hBridge7 : q11EdgeS002G038082F04AtanP6 = N3.frac (1700931940621560555137294060000076264266632026704122835189491712494291569800043771663596830338353562843462904395627972163966321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1a20bf923191792e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (33053991523 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33053991523 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G038082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (33053991523 : Int) * (1277828836568703433518148174366098126219451734727216718278899410963363775721140554905320660214544486814421383210628868653579 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (42237343531786875698609863822154933362643941677381066123374620279752719506251853113731985170328316828470269674794061147974480689610817 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G038082F04AtanDown * q11EdgeS002G038082F04AtanH0) = N3.frac (42237343531786875698609863822154933362643941677381066123374620279752719506251853113731985170328316828470269674794061147974480689610817) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (33053991523 : Int) * (1700931940621560555137294060000076264266632026704122835189491712494291569800043771663596830338353562843462904395627972163966321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (56222589946505001940539291960400774218422762822438385823504185163465066734061009633597477237693607888004670617858046430169422740391496883 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G038082F04AtanDown * q11EdgeS002G038082F04AtanP6) = N3.frac (56222589946505001940539291960400774218422762822438385823504185163465066734061009633597477237693607888004670617858046430169422740391496883) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (56222589946505001940539291960400774218422762822438385823504185163465066734061009633597477237693607888004670617858046430169422740391496883 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (56222589946505001940539291960400774218422762822438385823504185163465066734061009633597477237693607888004670617858046430169422740391496883 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G038082F04AtanDown * q11EdgeS002G038082F04AtanP6) / (13 : Rat)) = N3.frac (56222589946505001940539291960400774218422762822438385823504185163465066734061009633597477237693607888004670617858046430169422740391496883) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((42237343531786875698609863822154933362643941677381066123374620279752719506251853113731985170328316828470269674794061147974480689610817 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (56222589946505001940539291960400774218422762822438385823504185163465066734061009633597477237693607888004670617858046430169422740391496883 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (663803596917631362815684776138827594797520970283264042730127879718575748298839155185031586056616241652923224985659989460593034965978440485223892968849171018211 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G038082F04AtanDown * q11EdgeS002G038082F04AtanH0) - ((q11EdgeS002G038082F04AtanDown * q11EdgeS002G038082F04AtanP6) / (13 : Rat))) = N3.frac (663803596917631362815684776138827594797520970283264042730127879718575748298839155185031586056616241652923224985659989460593034965978440485223892968849171018211) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((42237343531786875698609863822154933362643941677381066123374620279752719506251853113731985170328316828470269674794061147974480689610817 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (56222589946505001940539291960400774218422762822438385823504185163465066734061009633597477237693607888004670617858046430169422740391496883 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (663803596917631362871345140185867546718654869324060809206366414912789750264108298496862002123336641190184727450976661269717658877657906451091621481836752932381 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G038082F04AtanDown * q11EdgeS002G038082F04AtanH0) + ((q11EdgeS002G038082F04AtanDown * q11EdgeS002G038082F04AtanP6) / (13 : Rat))) = N3.frac (663803596917631362871345140185867546718654869324060809206366414912789750264108298496862002123336641190184727450976661269717658877657906451091621481836752932381) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((8263497881 : Int) * 1099511627776 - (33053991523 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G038082F04AtanUp - q11EdgeS002G038082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((663803596917631362871345140185867546718654869324060809206366414912789750264108298496862002123336641190184727450976661269717658877657906451091621481836752932381 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (663803596937719814792628550194808124892373894501553038254415504268568425299297565636167193888810810963398298285390147571483910495990114174587841597782730214941 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G038082F04AtanDown * q11EdgeS002G038082F04AtanH0) + ((q11EdgeS002G038082F04AtanDown * q11EdgeS002G038082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G038082F04AtanUp - q11EdgeS002G038082F04AtanDown)) = N3.frac (663803596937719814792628550194808124892373894501553038254415504268568425299297565636167193888810810963398298285390147571483910495990114174587841597782730214941) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G038082F04AtanSeries.lo = N3.frac (663803596917631362815684776138827594797520970283264042730127879718575748298839155185031586056616241652923224985659989460593034965978440485223892968849171018211) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_51b32be713209792
  have hBridge52 : q11EdgeS002G038082F04AtanSeries.hi = N3.frac (663803596937719814792628550194808124892373894501553038254415504268568425299297565636167193888810810963398298285390147571483910495990114174587841597782730214941) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c4a64e5d0198143
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (663803596917631362815684776138827594797520970283264042730127879718575748298839155185031586056616241652923224985659989460593034965978440485223892968849171018211 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (663803596917631362815684776138827594797520970283264042730127879718575748298839155185031586056616241652923224985659989460593034965978440485223892968849171018211 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G038082F04AtanDown * q11EdgeS002G038082F04AtanH0) - ((q11EdgeS002G038082F04AtanDown * q11EdgeS002G038082F04AtanP6) / (13 : Rat))) = q11EdgeS002G038082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (663803596937719814792628550194808124892373894501553038254415504268568425299297565636167193888810810963398298285390147571483910495990114174587841597782730214941 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (663803596937719814792628550194808124892373894501553038254415504268568425299297565636167193888810810963398298285390147571483910495990114174587841597782730214941 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G038082F04AtanDown * q11EdgeS002G038082F04AtanH0) + ((q11EdgeS002G038082F04AtanDown * q11EdgeS002G038082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G038082F04AtanUp - q11EdgeS002G038082F04AtanDown)) = q11EdgeS002G038082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d8747c2b8de5e51a : q11EdgeS002G038082F04AtanShifted.lo = N3.frac (663803596917631362815684776138827594797520970283264042730127879718575748298839155185031586056616241652923224985659989460593034965978440485223892968849171018211) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G038082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_776f9503cbf98095 : q11EdgeS002G038082F04AtanShifted.hi = N3.frac (663803596937719814792628550194808124892373894501553038254415504268568425299297565636167193888810810963398298285390147571483910495990114174587841597782730214941) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G038082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F04AtanShifted_exact : atanS q11EdgeS002G038082F04AtanReduced = q11EdgeS002G038082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G038082F04AtanReduced q11EdgeS002G038082F04AtanRatio q11EdgeS002G038082F04AtanIndex q11EdgeS002G038082F04AtanSeries q11EdgeS002G038082F04AtanShifted
    q11EdgeS002G038082F04AtanIndex_exact q11EdgeS002G038082F04AtanRatio_exact q11EdgeS002G038082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082F04AtanSeries.lo = N3.frac (663803596917631362815684776138827594797520970283264042730127879718575748298839155185031586056616241652923224985659989460593034965978440485223892968849171018211) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_51b32be713209792
  have hBridge5 : q11EdgeS002G038082F04AtanSeries.hi = N3.frac (663803596937719814792628550194808124892373894501553038254415504268568425299297565636167193888810810963398298285390147571483910495990114174587841597782730214941) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c4a64e5d0198143
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (663803596917631362815684776138827594797520970283264042730127879718575748298839155185031586056616241652923224985659989460593034965978440485223892968849171018211 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (663803596917631362815684776138827594797520970283264042730127879718575748298839155185031586056616241652923224985659989460593034965978440485223892968849171018211 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G038082F04AtanSeries.lo) = N3.frac (663803596917631362815684776138827594797520970283264042730127879718575748298839155185031586056616241652923224985659989460593034965978440485223892968849171018211) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (663803596937719814792628550194808124892373894501553038254415504268568425299297565636167193888810810963398298285390147571483910495990114174587841597782730214941 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (663803596937719814792628550194808124892373894501553038254415504268568425299297565636167193888810810963398298285390147571483910495990114174587841597782730214941 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G038082F04AtanSeries.hi) = N3.frac (663803596937719814792628550194808124892373894501553038254415504268568425299297565636167193888810810963398298285390147571483910495990114174587841597782730214941) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G038082F04AtanShifted.lo = N3.frac (663803596917631362815684776138827594797520970283264042730127879718575748298839155185031586056616241652923224985659989460593034965978440485223892968849171018211) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d8747c2b8de5e51a
  have hBridge17 : q11EdgeS002G038082F04AtanShifted.hi = N3.frac (663803596937719814792628550194808124892373894501553038254415504268568425299297565636167193888810810963398298285390147571483910495990114174587841597782730214941) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_776f9503cbf98095
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (663803596917631362815684776138827594797520970283264042730127879718575748298839155185031586056616241652923224985659989460593034965978440485223892968849171018211 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (663803596917631362815684776138827594797520970283264042730127879718575748298839155185031586056616241652923224985659989460593034965978440485223892968849171018211 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G038082F04AtanSeries.lo) = q11EdgeS002G038082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (663803596937719814792628550194808124892373894501553038254415504268568425299297565636167193888810810963398298285390147571483910495990114174587841597782730214941 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (663803596937719814792628550194808124892373894501553038254415504268568425299297565636167193888810810963398298285390147571483910495990114174587841597782730214941 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G038082F04AtanSeries.hi) = q11EdgeS002G038082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G038082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_23ba4bbcb4e63206 : q11EdgeS002G038082F04AtanPositive.lo = N3.frac (649092464839548115280382853011982028551062862291346868667211488668852351252879263309489783000760473845294266583517665945441703046600095524144520233366836344030656629100656151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G038082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b72fe4cc49ea026c : q11EdgeS002G038082F04AtanPositive.hi = N3.frac (649092464839931272096624712570341779563571717220765640580875537148715481875248873930957049728114606708319869906860395671548120319921669201074683590355342674598298548811450857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G038082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F04AtanPositive_exact : atanP q11EdgeS002G038082F04AtanMagnitude = q11EdgeS002G038082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G038082F04AtanMagnitude q11EdgeS002G038082F04AtanReduced q11EdgeS002G038082F04AtanShifted q11EdgeS002G038082F04AtanPositive
    q11EdgeS002G038082F04AtanReduced_exact q11EdgeS002G038082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082F04AtanMagnitude = N3.frac (8678163977774451208309) (260886698525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (260886698525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260886698524999999999 rfl
  have hInt7 : (1 : Int) * 260886698525000000000 < (8678163977774451208309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8417277279249451208308 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G038082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G038082F04AtanShifted.lo = N3.frac (663803596917631362815684776138827594797520970283264042730127879718575748298839155185031586056616241652923224985659989460593034965978440485223892968849171018211) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d8747c2b8de5e51a
  have hBridge24 : q11EdgeS002G038082F04AtanShifted.hi = N3.frac (663803596937719814792628550194808124892373894501553038254415504268568425299297565636167193888810810963398298285390147571483910495990114174587841597782730214941) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_776f9503cbf98095
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (663803596937719814792628550194808124892373894501553038254415504268568425299297565636167193888810810963398298285390147571483910495990114174587841597782730214941 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (649092464839548115280382853011982028551062862291346868667211488668852351252879263309489783000760473845294266583517665945441703046600095524144520233366836344030656629100656151 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G038082F04AtanShifted.hi) = N3.frac (649092464839548115280382853011982028551062862291346868667211488668852351252879263309489783000760473845294266583517665945441703046600095524144520233366836344030656629100656151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (663803596917631362815684776138827594797520970283264042730127879718575748298839155185031586056616241652923224985659989460593034965978440485223892968849171018211 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (649092464839931272096624712570341779563571717220765640580875537148715481875248873930957049728114606708319869906860395671548120319921669201074683590355342674598298548811450857 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G038082F04AtanShifted.lo) = N3.frac (649092464839931272096624712570341779563571717220765640580875537148715481875248873930957049728114606708319869906860395671548120319921669201074683590355342674598298548811450857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G038082F04AtanPositive.lo = N3.frac (649092464839548115280382853011982028551062862291346868667211488668852351252879263309489783000760473845294266583517665945441703046600095524144520233366836344030656629100656151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_23ba4bbcb4e63206
  have hBridge46 : q11EdgeS002G038082F04AtanPositive.hi = N3.frac (649092464839931272096624712570341779563571717220765640580875537148715481875248873930957049728114606708319869906860395671548120319921669201074683590355342674598298548811450857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b72fe4cc49ea026c
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (649092464839548115280382853011982028551062862291346868667211488668852351252879263309489783000760473845294266583517665945441703046600095524144520233366836344030656629100656151 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (649092464839548115280382853011982028551062862291346868667211488668852351252879263309489783000760473845294266583517665945441703046600095524144520233366836344030656629100656151 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G038082F04AtanShifted.hi) = q11EdgeS002G038082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (649092464839931272096624712570341779563571717220765640580875537148715481875248873930957049728114606708319869906860395671548120319921669201074683590355342674598298548811450857 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (649092464839931272096624712570341779563571717220765640580875537148715481875248873930957049728114606708319869906860395671548120319921669201074683590355342674598298548811450857 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G038082F04AtanShifted.lo) = q11EdgeS002G038082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G038082F04AtanValue_exact : atanI q11EdgeS002G038082F04AtanArgument = q11EdgeS002G038082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G038082F04AtanArgument q11EdgeS002G038082F04AtanMagnitude q11EdgeS002G038082F04AtanPositive q11EdgeS002G038082F04AtanValue
    q11EdgeS002G038082F04AtanMagnitude_exact q11EdgeS002G038082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082F04AtanArgument = N3.frac (8678163977774451208309) (260886698525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (260886698525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260886698524999999999 rfl
  have hInt7 : (0 : Int) * 260886698525000000000 ≤ (8678163977774451208309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8678163977774451208309 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G038082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G038082F04AtanPositive.lo = N3.frac (649092464839548115280382853011982028551062862291346868667211488668852351252879263309489783000760473845294266583517665945441703046600095524144520233366836344030656629100656151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_23ba4bbcb4e63206
  have hBridge10 : q11EdgeS002G038082F04AtanPositive.hi = N3.frac (649092464839931272096624712570341779563571717220765640580875537148715481875248873930957049728114606708319869906860395671548120319921669201074683590355342674598298548811450857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b72fe4cc49ea026c
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1694064786770 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (649092464839548115280382853011982028551062862291346868667211488668852351252879263309489783000760473845294266583517665945441703046600095524144520233366836344030656629100656151 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 237469431291857685085253235844426002811554396679593657798451693928343059952957814230348681585683732417113376754343567669137791417299299558967205328888587108587535535676850176 rfl
  have hInt13 : (649092464839548115280382853011982028551062862291346868667211488668852351252879263309489783000760473845294266583517665945441703046600095524144520233366836344030656629100656151 : Int) * 1099511627776 < ((1694064786770 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 183815939944375773585444278137286008078727434646148780608047905145629359644323800983128179296660132608205739492873413469748469500156150526996176171864104091412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS002G038082F04AtanPositive.lo) = N3.frac (1694064786770) 1099511627776 := root129_rdn_cert (1694064786770 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1694064786772 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (649092464839931272096624712570341779563571717220765640580875537148715481875248873930957049728114606708319869906860395671548120319921669201074683590355342674598298548811450857 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 237469434775180944335870026228389212980348061717479699896441203143293173080449607911578830529596221804834279193616085319538502319241300789025004673444609123696921888300204031 rfl
  have hInt17 : (649092464839931272096624712570341779563571717220765640580875537148715481875248873930957049728114606708319869906860395671548120319921669201074683590355342674598298548811450857 : Int) * 1099511627776 ≤ (1694064786772 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 183815936461052514334827487753322797909933769608262738510058395930679246516832007301898030352747643220484837053600895819347758598214149296938376827308082076303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS002G038082F04AtanPositive.hi) = N3.frac (1694064786772) 1099511627776 := root129_rup_cert (1694064786772 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G038082F04AtanValue.lo = N3.frac (847032393385) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G038082F04AtanValue.hi = N3.frac (423516196693) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1694064786770 : Int) * 549755813888 = (847032393385 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G038082F04AtanPositive.lo) = q11EdgeS002G038082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1694064786772 : Int) * 274877906944 = (423516196693 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G038082F04AtanPositive.hi) = q11EdgeS002G038082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G038082F04 : EV := ⟨⟨((3695031540281 : Rat) / 549755813888), ((1847515770209 : Rat) / 274877906944)⟩, ⟨((4243776255499 : Rat) / 2199023255552), ((2121888127789 : Rat) / 1099511627776)⟩, ⟨((847032393385 : Rat) / 549755813888), ((423516196693 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G038082F04AtU_exact : edge q11EdgeS002G038082F04U q11EdgeS002G038082Y = q11EdgeS002G038082F04 := by
  refine q11Edge082_exact q11EdgeS002G038082F04U q11EdgeS002G038082Y q11EdgeS002G038082F04LogArgument q11EdgeS002G038082F04AtanArgument q11EdgeS002G038082F04LogValue q11EdgeS002G038082F04AtanValue q11EdgeS002G038082F04
    q11EdgeS002G038082F04LogArgument_exact q11EdgeS002G038082F04AtanArgument_exact q11EdgeS002G038082F04LogValue_exact q11EdgeS002G038082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082F04U = N3.frac (8678163977774451208309) (1260383001005667205000) := rfl
  have hBridge5 : q11EdgeS002G038082Y = N3.frac (52177339705000000) (252076600201133441) := rfl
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
  have hInt17 : 0 < (1260383001005667205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1260383001005667204999 rfl
  have hInt18 : (0 : Int) * 1260383001005667205000 ≤ (8678163977774451208309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8678163977774451208309 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G038082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (252076600201133441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252076600201133440 rfl
  have hInt22 : (0 : Int) * 252076600201133441 ≤ (52177339705000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52177339705000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G038082F04LogValue.lo = N3.frac (4243776255499) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G038082F04LogValue.hi = N3.frac (2121888127789) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4243776255499 : Int) * (2199023255552 : Int) = (4243776255499 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F04LogValue.lo) = N3.frac (4243776255499) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2121888127789 : Int) * (1099511627776 : Int) = (2121888127789 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F04LogValue.hi) = N3.frac (2121888127789) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G038082F04AtanValue.lo = N3.frac (847032393385) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G038082F04AtanValue.hi = N3.frac (423516196693) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4243776255499 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2044752999947 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F04LogValue.lo) - (1 : Rat)) = N3.frac (2044752999947) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2771611530113881987140980572160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8678163977774451208309 : Int) * (2044752999947 : Int) * (2771611530113881987140980572160000 : Int) = (17744701827586299740721406762959623 : Int) * 1260383001005667205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G038082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F04LogValue.lo) - (1 : Rat))) = N3.frac (17744701827586299740721406762959623) (2771611530113881987140980572160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2165321507901470302453891072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52177339705000000 : Int) * (847032393385 : Int) * (2165321507901470302453891072 : Int) = (690560889543567810178515625 : Int) * 252076600201133441 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G038082Y * q11EdgeS002G038082F04AtanValue.lo) = N3.frac (690560889543567810178515625) (2165321507901470302453891072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2771611530113881987140980572160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2165321507901470302453891072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2771611530113881987140980572160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((17744701827586299740721406762959623 : Int) * 2165321507901470302453891072 + (690560889543567810178515625 : Int) * 2771611530113881987140980572160000) * (2771611530113881987140980572160000 : Int) = (18628619766202066537749906762959623 : Int) * 2771611530113881987140980572160000 * 2165321507901470302453891072 := rfl
  have hBridge57 : ((q11EdgeS002G038082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082F04AtanValue.lo)) = N3.frac (18628619766202066537749906762959623) (2771611530113881987140980572160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2121888127789 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1022376500013 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F04LogValue.hi) - (1 : Rat)) = N3.frac (1022376500013) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1385805765056940993570490286080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8678163977774451208309 : Int) * (1022376500013 : Int) * (1385805765056940993570490286080000 : Int) = (8872350914135937347482794204208017 : Int) * 1260383001005667205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G038082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F04LogValue.hi) - (1 : Rat))) = N3.frac (8872350914135937347482794204208017) (1385805765056940993570490286080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1082660753950735151226945536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52177339705000000 : Int) * (423516196693 : Int) * (1082660753950735151226945536 : Int) = (345280444772191540555703125 : Int) * 252076600201133441 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G038082Y * q11EdgeS002G038082F04AtanValue.hi) = N3.frac (345280444772191540555703125) (1082660753950735151226945536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1385805765056940993570490286080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1082660753950735151226945536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1385805765056940993570490286080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((8872350914135937347482794204208017 : Int) * 1082660753950735151226945536 + (345280444772191540555703125 : Int) * 1385805765056940993570490286080000) * (1385805765056940993570490286080000 : Int) = (9314309883444342519394094204208017 : Int) * 1385805765056940993570490286080000 * 1082660753950735151226945536 := rfl
  have hBridge77 : ((q11EdgeS002G038082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082F04AtanValue.hi)) = N3.frac (9314309883444342519394094204208017) (1385805765056940993570490286080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2771611530113881987140980572160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7390063080562 : Int) * 2771611530113881987140980572160000 ≤ (18628619766202066537749906762959623 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2449579684863579243843133739368448 rfl
  have hInt80 : (18628619766202066537749906762959623 : Int) * 1099511627776 < ((7390063080562 : Int)+1) * 2771611530113881987140980572160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 322031845250302743297846832791551 rfl
  have hBridge81 : (rdn ((q11EdgeS002G038082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082F04AtanValue.lo))) = N3.frac (7390063080562) 1099511627776 := root129_rdn_cert (7390063080562 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1385805765056940993570490286080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7390063080836 : Int)-1) * 1385805765056940993570490286080000 < (9314309883444342519394094204208017 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 372328850745997420038805302280191 rfl
  have hInt84 : (9314309883444342519394094204208017 : Int) * 1099511627776 ≤ (7390063080836 : Int) * 1385805765056940993570490286080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1013476914310943573531684983799808 rfl
  have hBridge85 : (rup ((q11EdgeS002G038082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082F04AtanValue.hi))) = N3.frac (7390063080836) 1099511627776 := root129_rup_cert (7390063080836 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G038082F04.g.lo = N3.frac (3695031540281) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7390063080562 : Int) * 549755813888 = (3695031540281 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G038082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082F04AtanValue.lo))) = q11EdgeS002G038082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G038082F04.g.hi = N3.frac (1847515770209) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7390063080836 : Int) * 274877906944 = (1847515770209 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G038082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082F04AtanValue.hi))) = q11EdgeS002G038082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G038082F04.l.lo = N3.frac (4243776255499) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4243776255499 : Int) * 2199023255552 = (4243776255499 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F04LogValue.lo) = q11EdgeS002G038082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G038082F04.l.hi = N3.frac (2121888127789) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2121888127789 : Int) * 1099511627776 = (2121888127789 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F04LogValue.hi) = q11EdgeS002G038082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G038082F04.a.lo = N3.frac (847032393385) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (847032393385 : Int) * 549755813888 = (847032393385 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G038082F04AtanValue.lo = q11EdgeS002G038082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G038082F04.a.hi = N3.frac (423516196693) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (423516196693 : Int) * 274877906944 = (423516196693 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G038082F04AtanValue.hi = q11EdgeS002G038082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G038082F04_exact : edge (q11EdgeS002G038082X + frequencyEdge 4) q11EdgeS002G038082Y = q11EdgeS002G038082F04 := by
  rw [q11EdgeS002G038082F04U_exact]
  exact q11EdgeS002G038082F04AtU_exact

end Li2Lean.P0.Q11Data
end
