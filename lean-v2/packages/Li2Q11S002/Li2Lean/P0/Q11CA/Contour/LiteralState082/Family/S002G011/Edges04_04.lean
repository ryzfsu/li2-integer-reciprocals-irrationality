/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G011.Coordinates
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
def q11EdgeS002G011082P04U : Rat := ((129058730882836543811 : Rat) / 78511046564278445000)
def q11EdgeS002G011082P04LogArgument : Rat := ((16814317484880035924363465648151722403721 : Rat) / 6163984432618298222817103491618025000000)
def q11EdgeS002G011082P04AtanArgument : Rat := ((129058730882836543811 : Rat) / 12576226293750000000)
theorem q11EdgeS002G011082P04U_exact : q11EdgeS002G011082X - pinnedEdge 4 = q11EdgeS002G011082P04U := by
  have hBridge1 : q11EdgeS002G011082X = N3.frac (187942015806045377561) (78511046564278445000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187942015806045377561 : Int) * 32 - (24 : Int) * 78511046564278445000) * (78511046564278445000 : Int) = (129058730882836543811 : Int) * 78511046564278445000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G011082X - pinnedEdge 4) = N3.frac (129058730882836543811) (78511046564278445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G011082P04U = N3.frac (129058730882836543811) (78511046564278445000) := rfl
  have hInt9 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (129058730882836543811 : Int) * 78511046564278445000 = (129058730882836543811 : Int) * 78511046564278445000 := rfl
  have hBridge12 : (q11EdgeS002G011082X - pinnedEdge 4) = q11EdgeS002G011082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G011082P04LogArgument_exact : q11EdgeS002G011082P04U ^ 2 + q11EdgeS002G011082Y ^ 2 = q11EdgeS002G011082P04LogArgument := by
  have hBridge1 : q11EdgeS002G011082P04U = N3.frac (129058730882836543811) (78511046564278445000) := rfl
  have hInt2 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (129058730882836543811 : Int) * (129058730882836543811 : Int) * (6163984432618298222817103491618025000000 : Int) = (16656156017088427063074403148151722403721 : Int) * 78511046564278445000 * 78511046564278445000 := rfl
  have hBridge6 : (q11EdgeS002G011082P04U * q11EdgeS002G011082P04U) = N3.frac (16656156017088427063074403148151722403721) (6163984432618298222817103491618025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P04U ^ 2) = (q11EdgeS002G011082P04U * q11EdgeS002G011082P04U) := pow_two q11EdgeS002G011082P04U
  have hBridge8 : (q11EdgeS002G011082P04U ^ 2) = N3.frac (16656156017088427063074403148151722403721) (6163984432618298222817103491618025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082Y = N3.frac (2515245258750000) (15702209312855689) := rfl
  have hInt10 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (246559377304731928912684139664721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2515245258750000 : Int) * (2515245258750000 : Int) * (246559377304731928912684139664721 : Int) = (6326458711664354451562500000000 : Int) * 15702209312855689 * 15702209312855689 := rfl
  have hBridge14 : (q11EdgeS002G011082Y * q11EdgeS002G011082Y) = N3.frac (6326458711664354451562500000000) (246559377304731928912684139664721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G011082Y ^ 2) = (q11EdgeS002G011082Y * q11EdgeS002G011082Y) := pow_two q11EdgeS002G011082Y
  have hBridge16 : (q11EdgeS002G011082Y ^ 2) = N3.frac (6326458711664354451562500000000) (246559377304731928912684139664721) := hBridge15.trans hBridge14
  have hInt17 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (246559377304731928912684139664721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((16656156017088427063074403148151722403721 : Int) * 246559377304731928912684139664721 + (6326458711664354451562500000000 : Int) * 6163984432618298222817103491618025000000) * (6163984432618298222817103491618025000000 : Int) = (16814317484880035924363465648151722403721 : Int) * 6163984432618298222817103491618025000000 * 246559377304731928912684139664721 := rfl
  have hBridge21 : ((q11EdgeS002G011082P04U ^ 2) + (q11EdgeS002G011082Y ^ 2)) = N3.frac (16814317484880035924363465648151722403721) (6163984432618298222817103491618025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G011082P04LogArgument = N3.frac (16814317484880035924363465648151722403721) (6163984432618298222817103491618025000000) := rfl
  have hInt23 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16814317484880035924363465648151722403721 : Int) * 6163984432618298222817103491618025000000 = (16814317484880035924363465648151722403721 : Int) * 6163984432618298222817103491618025000000 := rfl
  have hBridge26 : ((q11EdgeS002G011082P04U ^ 2) + (q11EdgeS002G011082Y ^ 2)) = q11EdgeS002G011082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G011082P04AtanArgument_exact : q11EdgeS002G011082P04U / q11EdgeS002G011082Y = q11EdgeS002G011082P04AtanArgument := by
  have hBridge1 : q11EdgeS002G011082P04U = N3.frac (129058730882836543811) (78511046564278445000) := rfl
  have hBridge2 : q11EdgeS002G011082Y = N3.frac (2515245258750000) (15702209312855689) := rfl
  have hInt3 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12576226293750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2515245258750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (129058730882836543811 : Int) * 15702209312855689 * (12576226293750000000 : Int) = (129058730882836543811 : Int) * 78511046564278445000 * (2515245258750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G011082P04U / q11EdgeS002G011082Y) = N3.frac (129058730882836543811) (12576226293750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G011082P04AtanArgument = N3.frac (129058730882836543811) (12576226293750000000) := rfl
  have hInt10 : (12576226293750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12576226293750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (129058730882836543811 : Int) * 12576226293750000000 = (129058730882836543811 : Int) * 12576226293750000000 := rfl
  have hBridge13 : (q11EdgeS002G011082P04U / q11EdgeS002G011082Y) = q11EdgeS002G011082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G011082P04LogK : Int := 2
def q11EdgeS002G011082P04LogDown : Rat := ((749820906827 : Rat) / 1099511627776)
def q11EdgeS002G011082P04LogUp : Rat := ((187455226707 : Rat) / 274877906944)
def q11EdgeS002G011082P04LogY : Rat := ((-349690720949 : Rat) / 1849332534603)
theorem q11EdgeS002G011082P04LogK_exact : logRed q11EdgeS002G011082P04LogArgument = q11EdgeS002G011082P04LogK := by
  have hBridge1 : q11EdgeS002G011082P04LogArgument = N3.frac (16814317484880035924363465648151722403721) (6163984432618298222817103491618025000000) := rfl
  have hInt2 : (6163984432618298222817103491618025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1269505181556832396224696203442736053319 : Int) * 16814317484880035924363465648151722403721 + (3462997579688839521762854614998328844300 : Int) * 6163984432618298222817103491618025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G011082P04LogArgument.num = (16814317484880035924363465648151722403721 : Int) ∧ q11EdgeS002G011082P04LogArgument.den = (6163984432618298222817103491618025000000 : Nat) := N3.canonical hInt2 (-1269505181556832396224696203442736053319) (3462997579688839521762854614998328844300) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 16814317484880035924363465648151722403721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (16814317484880035924363465648151722403721 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 16814317484880035924363465648151722403721 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6163984432618298222817103491618025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6163984432618298222817103491618025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6163984432618298222817103491618025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12327968865236596445634206983236050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16814317484880035924363465648151722403721 : Int) * 1 * (12327968865236596445634206983236050000000 : Int) = (16814317484880035924363465648151722403721 : Int) * 6163984432618298222817103491618025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G011082P04LogArgument / pow2z (1 : Int)) = N3.frac (16814317484880035924363465648151722403721) (12327968865236596445634206983236050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (12327968865236596445634206983236050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12327968865236596445634206983236049999999 rfl
  have hInt41 : (4 : Int) * 12327968865236596445634206983236050000000 < (16814317484880035924363465648151722403721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1131076993693721990553569011510967211162 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G011082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (133 : Int) - 132 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G011082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G011082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 16814317484880035924363465648151722403721 : Int) - (Nat.log2 6163984432618298222817103491618025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G011082P04LogArgument (1) he hBridge42
theorem q11EdgeS002G011082P04LogDown_exact : rdn (q11EdgeS002G011082P04LogArgument / pow2z q11EdgeS002G011082P04LogK) = q11EdgeS002G011082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G011082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G011082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G011082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P04LogArgument = N3.frac (16814317484880035924363465648151722403721) (6163984432618298222817103491618025000000) := rfl
  have hInt10 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24655937730473192891268413966472100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16814317484880035924363465648151722403721 : Int) * 1 * (24655937730473192891268413966472100000000 : Int) = (16814317484880035924363465648151722403721 : Int) * 6163984432618298222817103491618025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P04LogArgument / pow2z q11EdgeS002G011082P04LogK) = N3.frac (16814317484880035924363465648151722403721) (24655937730473192891268413966472100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24655937730473192891268413966472100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (749820906827 : Int) * 24655937730473192891268413966472100000000 ≤ (16814317484880035924363465648151722403721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9452761737258760861817189938337449354496 rfl
  have hInt18 : (16814317484880035924363465648151722403721 : Int) * 1099511627776 < ((749820906827 : Int)+1) * 24655937730473192891268413966472100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15203175993214432029451224028134650645503 rfl
  have hBridge19 : (rdn (q11EdgeS002G011082P04LogArgument / pow2z q11EdgeS002G011082P04LogK)) = N3.frac (749820906827) 1099511627776 := root129_rdn_cert (749820906827 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G011082P04LogDown = N3.frac (749820906827) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (749820906827 : Int) * 1099511627776 = (749820906827 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G011082P04LogArgument / pow2z q11EdgeS002G011082P04LogK)) = q11EdgeS002G011082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G011082P04LogUp_exact : rup (q11EdgeS002G011082P04LogArgument / pow2z q11EdgeS002G011082P04LogK) = q11EdgeS002G011082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G011082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G011082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G011082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P04LogArgument = N3.frac (16814317484880035924363465648151722403721) (6163984432618298222817103491618025000000) := rfl
  have hInt10 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24655937730473192891268413966472100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16814317484880035924363465648151722403721 : Int) * 1 * (24655937730473192891268413966472100000000 : Int) = (16814317484880035924363465648151722403721 : Int) * 6163984432618298222817103491618025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P04LogArgument / pow2z q11EdgeS002G011082P04LogK) = N3.frac (16814317484880035924363465648151722403721) (24655937730473192891268413966472100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24655937730473192891268413966472100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((749820906828 : Int)-1) * 24655937730473192891268413966472100000000 < (16814317484880035924363465648151722403721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9452761737258760861817189938337449354495 rfl
  have hInt18 : (16814317484880035924363465648151722403721 : Int) * 1099511627776 ≤ (749820906828 : Int) * 24655937730473192891268413966472100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15203175993214432029451224028134650645504 rfl
  have hBridge19 : (rup (q11EdgeS002G011082P04LogArgument / pow2z q11EdgeS002G011082P04LogK)) = N3.frac (749820906828) 1099511627776 := root129_rup_cert (749820906828 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G011082P04LogUp = N3.frac (187455226707) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (749820906828 : Int) * 274877906944 = (187455226707 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G011082P04LogArgument / pow2z q11EdgeS002G011082P04LogK)) = q11EdgeS002G011082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G011082P04LogY_exact : logCoordinate q11EdgeS002G011082P04LogDown = q11EdgeS002G011082P04LogY := by
  have hBridge1 : q11EdgeS002G011082P04LogDown = N3.frac (749820906827) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((749820906827 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-349690720949 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G011082P04LogDown - (1 : Rat)) = N3.frac (-349690720949) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((749820906827 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1849332534603 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G011082P04LogDown + (1 : Rat)) = N3.frac (1849332534603) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1849332534603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1849332534603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-349690720949 : Int) * 1099511627776 * (1849332534603 : Int) = (-349690720949 : Int) * 1099511627776 * (1849332534603 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G011082P04LogDown - (1 : Rat)) / (q11EdgeS002G011082P04LogDown + (1 : Rat))) = N3.frac (-349690720949) (1849332534603) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G011082P04LogDown = ((q11EdgeS002G011082P04LogDown - (1 : Rat)) / (q11EdgeS002G011082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G011082P04LogDown = N3.frac (-349690720949) (1849332534603) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G011082P04LogY = N3.frac (-349690720949) (1849332534603) := rfl
  have hInt23 : (1849332534603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1849332534603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-349690720949 : Int) * 1849332534603 = (-349690720949 : Int) * 1849332534603 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G011082P04LogDown = q11EdgeS002G011082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G011082P04LogH0 : Rat := ((60778175660394809042421870737871009382775416242443261881897871483641880479968298160989560157223985493834031232274444417248356 : Rat) / 60046759605540647036965139660811304564561351961943425877448984609417324540393615384723782908563667130948174585778284962387955)
def q11EdgeS002G011082P04LogH1 : Rat := ((5981309455667923763534789123767058009796719782051348518515893717813517746619224991659145797847519801 : Rat) / 17557373808510662501352761557204612696591689830784482716632859733378379028144141249744855316055313995)
def q11EdgeS002G011082P04LogH2 : Rat := ((1053710547962283121447296866360338310356827523975434727290117827309063733536 : Rat) / 5133688763170698195042239969734291380870049738221430009964590223277522099555)
def q11EdgeS002G011082P04LogH3 : Rat := ((44115147506350139739077335024556511514923346727725 : Rat) / 300213011405271042160182877139497047690828137673279)
def q11EdgeS002G011082P04LogH4 : Rat := ((1434107091178266689007004 : Rat) / 12540113019650906038681233)
def q11EdgeS002G011082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G011082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G011082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G011082P04LogP1 : Rat := ((122283600317831387460601 : Rat) / 3420030823541156192367609)
def q11EdgeS002G011082P04LogP2 : Rat := ((14953278906691132604371087742330678579327281201 : Rat) / 11696610833971599045201930278162222637304992376881)
def q11EdgeS002G011082P04LogP3 : Rat := ((1828540781266877164938853818997095215672611094194635795369580835461801 : Rat) / 40002769583148297623705765997929543227558829128998155921802001739824847529)
def q11EdgeS002G011082P04LogP4 : Rat := ((223600550061293954024859723744161761045318035250230341160144760450582185290067299742528002401 : Rat) / 136810705001381785724826713432763215817597583097021943246489816104247109310214087660349521943288161)
def q11EdgeS002G011082P04LogP5 : Rat := ((27342680294542518419328965895659034118809431777005719245220811583738155416631591371327089561705629818157300620903001 : Rat) / 467896828095121924963364724629698477126452093209948773071031048904550580834235964036808697988807795825570191577493129577049)
def q11EdgeS002G011082P04LogP6 : Rat := ((3343561388756081520287938580033362430925194145214627834420229175942938058698326483785772965749835077726371276230921653474232823580930163601 : Rat) / 1600221574322454625230638383792579922570220408457242558863861417726590737874461067313401505673721762085849280812888202342669220845016079308097405841)
theorem q11EdgeS002G011082P04LogH6_exact : hsum (q11EdgeS002G011082P04LogY ^ 2) 6 0 = q11EdgeS002G011082P04LogH6 := by
  have hBridge1 : q11EdgeS002G011082P04LogY = N3.frac (-349690720949) (1849332534603) := rfl
  have hInt2 : (1849332534603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849332534603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3420030823541156192367609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349690720949 : Int) * (-349690720949 : Int) * (3420030823541156192367609 : Int) = (122283600317831387460601 : Int) * 1849332534603 * 1849332534603 := rfl
  have hBridge6 : (q11EdgeS002G011082P04LogY * q11EdgeS002G011082P04LogY) = N3.frac (122283600317831387460601) (3420030823541156192367609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P04LogY ^ 2) = (q11EdgeS002G011082P04LogY * q11EdgeS002G011082P04LogY) := pow_two q11EdgeS002G011082P04LogY
  have hBridge8 : (q11EdgeS002G011082P04LogY ^ 2) = N3.frac (122283600317831387460601) (3420030823541156192367609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G011082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G011082P04LogH5_exact : hsum (q11EdgeS002G011082P04LogY ^ 2) 5 1 = q11EdgeS002G011082P04LogH5 := by
  have hBridge1 : q11EdgeS002G011082P04LogY = N3.frac (-349690720949) (1849332534603) := rfl
  have hInt2 : (1849332534603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849332534603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3420030823541156192367609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349690720949 : Int) * (-349690720949 : Int) * (3420030823541156192367609 : Int) = (122283600317831387460601 : Int) * 1849332534603 * 1849332534603 := rfl
  have hBridge6 : (q11EdgeS002G011082P04LogY * q11EdgeS002G011082P04LogY) = N3.frac (122283600317831387460601) (3420030823541156192367609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P04LogY ^ 2) = (q11EdgeS002G011082P04LogY * q11EdgeS002G011082P04LogY) := pow_two q11EdgeS002G011082P04LogY
  have hBridge8 : (q11EdgeS002G011082P04LogY ^ 2) = N3.frac (122283600317831387460601) (3420030823541156192367609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3420030823541156192367609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122283600317831387460601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3420030823541156192367609 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G011082P04LogY ^ 2) * q11EdgeS002G011082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G011082P04LogY ^ 2) * q11EdgeS002G011082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G011082P04LogY ^ 2) * q11EdgeS002G011082P04LogH6)) = q11EdgeS002G011082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082P04LogY ^ 2) 5 0 q11EdgeS002G011082P04LogH6 q11EdgeS002G011082P04LogH5 q11EdgeS002G011082P04LogH6_exact hBridge32
theorem q11EdgeS002G011082P04LogH4_exact : hsum (q11EdgeS002G011082P04LogY ^ 2) 4 2 = q11EdgeS002G011082P04LogH4 := by
  have hBridge1 : q11EdgeS002G011082P04LogY = N3.frac (-349690720949) (1849332534603) := rfl
  have hInt2 : (1849332534603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849332534603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3420030823541156192367609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349690720949 : Int) * (-349690720949 : Int) * (3420030823541156192367609 : Int) = (122283600317831387460601 : Int) * 1849332534603 * 1849332534603 := rfl
  have hBridge6 : (q11EdgeS002G011082P04LogY * q11EdgeS002G011082P04LogY) = N3.frac (122283600317831387460601) (3420030823541156192367609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P04LogY ^ 2) = (q11EdgeS002G011082P04LogY * q11EdgeS002G011082P04LogY) := pow_two q11EdgeS002G011082P04LogY
  have hBridge8 : (q11EdgeS002G011082P04LogY ^ 2) = N3.frac (122283600317831387460601) (3420030823541156192367609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P04LogH4 = N3.frac (1434107091178266689007004) (12540113019650906038681233) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3420030823541156192367609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37620339058952718116043699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122283600317831387460601 : Int) * (1 : Int) * (37620339058952718116043699 : Int) = (122283600317831387460601 : Int) * 3420030823541156192367609 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G011082P04LogY ^ 2) * q11EdgeS002G011082P04LogH5) = N3.frac (122283600317831387460601) (37620339058952718116043699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37620339058952718116043699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12540113019650906038681233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37620339058952718116043699 + (122283600317831387460601 : Int) * 9) * (12540113019650906038681233 : Int) = (1434107091178266689007004 : Int) * 9 * 37620339058952718116043699 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G011082P04LogY ^ 2) * q11EdgeS002G011082P04LogH5)) = N3.frac (1434107091178266689007004) (12540113019650906038681233) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12540113019650906038681233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12540113019650906038681233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1434107091178266689007004 : Int) * 12540113019650906038681233 = (1434107091178266689007004 : Int) * 12540113019650906038681233 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G011082P04LogY ^ 2) * q11EdgeS002G011082P04LogH5)) = q11EdgeS002G011082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082P04LogY ^ 2) 4 1 q11EdgeS002G011082P04LogH5 q11EdgeS002G011082P04LogH4 q11EdgeS002G011082P04LogH5_exact hBridge32
theorem q11EdgeS002G011082P04LogH3_exact : hsum (q11EdgeS002G011082P04LogY ^ 2) 3 3 = q11EdgeS002G011082P04LogH3 := by
  have hBridge1 : q11EdgeS002G011082P04LogY = N3.frac (-349690720949) (1849332534603) := rfl
  have hInt2 : (1849332534603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849332534603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3420030823541156192367609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349690720949 : Int) * (-349690720949 : Int) * (3420030823541156192367609 : Int) = (122283600317831387460601 : Int) * 1849332534603 * 1849332534603 := rfl
  have hBridge6 : (q11EdgeS002G011082P04LogY * q11EdgeS002G011082P04LogY) = N3.frac (122283600317831387460601) (3420030823541156192367609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P04LogY ^ 2) = (q11EdgeS002G011082P04LogY * q11EdgeS002G011082P04LogY) := pow_two q11EdgeS002G011082P04LogY
  have hBridge8 : (q11EdgeS002G011082P04LogY ^ 2) = N3.frac (122283600317831387460601) (3420030823541156192367609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P04LogH3 = N3.frac (44115147506350139739077335024556511514923346727725) (300213011405271042160182877139497047690828137673279) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082P04LogH4 = N3.frac (1434107091178266689007004) (12540113019650906038681233) := rfl
  have hInt19 : (3420030823541156192367609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12540113019650906038681233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42887573057895863165740411019928149670118305381897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122283600317831387460601 : Int) * (1434107091178266689007004 : Int) * (42887573057895863165740411019928149670118305381897 : Int) = (175367778350610939048132000661194549257863049404 : Int) * 3420030823541156192367609 * 12540113019650906038681233 := rfl
  have hBridge23 : ((q11EdgeS002G011082P04LogY ^ 2) * q11EdgeS002G011082P04LogH4) = N3.frac (175367778350610939048132000661194549257863049404) (42887573057895863165740411019928149670118305381897) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42887573057895863165740411019928149670118305381897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (300213011405271042160182877139497047690828137673279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42887573057895863165740411019928149670118305381897 + (175367778350610939048132000661194549257863049404 : Int) * 7) * (300213011405271042160182877139497047690828137673279 : Int) = (44115147506350139739077335024556511514923346727725 : Int) * 7 * 42887573057895863165740411019928149670118305381897 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G011082P04LogY ^ 2) * q11EdgeS002G011082P04LogH4)) = N3.frac (44115147506350139739077335024556511514923346727725) (300213011405271042160182877139497047690828137673279) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (300213011405271042160182877139497047690828137673279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (300213011405271042160182877139497047690828137673279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44115147506350139739077335024556511514923346727725 : Int) * 300213011405271042160182877139497047690828137673279 = (44115147506350139739077335024556511514923346727725 : Int) * 300213011405271042160182877139497047690828137673279 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G011082P04LogY ^ 2) * q11EdgeS002G011082P04LogH4)) = q11EdgeS002G011082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082P04LogY ^ 2) 3 2 q11EdgeS002G011082P04LogH4 q11EdgeS002G011082P04LogH3 q11EdgeS002G011082P04LogH4_exact hBridge32
theorem q11EdgeS002G011082P04LogH2_exact : hsum (q11EdgeS002G011082P04LogY ^ 2) 2 4 = q11EdgeS002G011082P04LogH2 := by
  have hBridge1 : q11EdgeS002G011082P04LogY = N3.frac (-349690720949) (1849332534603) := rfl
  have hInt2 : (1849332534603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849332534603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3420030823541156192367609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349690720949 : Int) * (-349690720949 : Int) * (3420030823541156192367609 : Int) = (122283600317831387460601 : Int) * 1849332534603 * 1849332534603 := rfl
  have hBridge6 : (q11EdgeS002G011082P04LogY * q11EdgeS002G011082P04LogY) = N3.frac (122283600317831387460601) (3420030823541156192367609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P04LogY ^ 2) = (q11EdgeS002G011082P04LogY * q11EdgeS002G011082P04LogY) := pow_two q11EdgeS002G011082P04LogY
  have hBridge8 : (q11EdgeS002G011082P04LogY ^ 2) = N3.frac (122283600317831387460601) (3420030823541156192367609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P04LogH2 = N3.frac (1053710547962283121447296866360338310356827523975434727290117827309063733536) (5133688763170698195042239969734291380870049738221430009964590223277522099555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082P04LogH3 = N3.frac (44115147506350139739077335024556511514923346727725) (300213011405271042160182877139497047690828137673279) := rfl
  have hInt19 : (3420030823541156192367609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (300213011405271042160182877139497047690828137673279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1026737752634139639008447993946858276174009947644286001992918044655504419911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122283600317831387460601 : Int) * (44115147506350139739077335024556511514923346727725 : Int) * (1026737752634139639008447993946858276174009947644286001992918044655504419911 : Int) = (5394559065628696487769774482696006836563515266229745059439956530711862725 : Int) * 3420030823541156192367609 * 300213011405271042160182877139497047690828137673279 := rfl
  have hBridge23 : ((q11EdgeS002G011082P04LogY ^ 2) * q11EdgeS002G011082P04LogH3) = N3.frac (5394559065628696487769774482696006836563515266229745059439956530711862725) (1026737752634139639008447993946858276174009947644286001992918044655504419911) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1026737752634139639008447993946858276174009947644286001992918044655504419911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5133688763170698195042239969734291380870049738221430009964590223277522099555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1026737752634139639008447993946858276174009947644286001992918044655504419911 + (5394559065628696487769774482696006836563515266229745059439956530711862725 : Int) * 5) * (5133688763170698195042239969734291380870049738221430009964590223277522099555 : Int) = (1053710547962283121447296866360338310356827523975434727290117827309063733536 : Int) * 5 * 1026737752634139639008447993946858276174009947644286001992918044655504419911 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G011082P04LogY ^ 2) * q11EdgeS002G011082P04LogH3)) = N3.frac (1053710547962283121447296866360338310356827523975434727290117827309063733536) (5133688763170698195042239969734291380870049738221430009964590223277522099555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5133688763170698195042239969734291380870049738221430009964590223277522099555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5133688763170698195042239969734291380870049738221430009964590223277522099555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1053710547962283121447296866360338310356827523975434727290117827309063733536 : Int) * 5133688763170698195042239969734291380870049738221430009964590223277522099555 = (1053710547962283121447296866360338310356827523975434727290117827309063733536 : Int) * 5133688763170698195042239969734291380870049738221430009964590223277522099555 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G011082P04LogY ^ 2) * q11EdgeS002G011082P04LogH3)) = q11EdgeS002G011082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082P04LogY ^ 2) 2 3 q11EdgeS002G011082P04LogH3 q11EdgeS002G011082P04LogH2 q11EdgeS002G011082P04LogH3_exact hBridge32
theorem q11EdgeS002G011082P04LogH1_exact : hsum (q11EdgeS002G011082P04LogY ^ 2) 1 5 = q11EdgeS002G011082P04LogH1 := by
  have hBridge1 : q11EdgeS002G011082P04LogY = N3.frac (-349690720949) (1849332534603) := rfl
  have hInt2 : (1849332534603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849332534603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3420030823541156192367609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349690720949 : Int) * (-349690720949 : Int) * (3420030823541156192367609 : Int) = (122283600317831387460601 : Int) * 1849332534603 * 1849332534603 := rfl
  have hBridge6 : (q11EdgeS002G011082P04LogY * q11EdgeS002G011082P04LogY) = N3.frac (122283600317831387460601) (3420030823541156192367609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P04LogY ^ 2) = (q11EdgeS002G011082P04LogY * q11EdgeS002G011082P04LogY) := pow_two q11EdgeS002G011082P04LogY
  have hBridge8 : (q11EdgeS002G011082P04LogY ^ 2) = N3.frac (122283600317831387460601) (3420030823541156192367609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P04LogH1 = N3.frac (5981309455667923763534789123767058009796719782051348518515893717813517746619224991659145797847519801) (17557373808510662501352761557204612696591689830784482716632859733378379028144141249744855316055313995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082P04LogH2 = N3.frac (1053710547962283121447296866360338310356827523975434727290117827309063733536) (5133688763170698195042239969734291380870049738221430009964590223277522099555) := rfl
  have hInt19 : (3420030823541156192367609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5133688763170698195042239969734291380870049738221430009964590223277522099555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17557373808510662501352761557204612696591689830784482716632859733378379028144141249744855316055313995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122283600317831387460601 : Int) * (1053710547962283121447296866360338310356827523975434727290117827309063733536 : Int) * (17557373808510662501352761557204612696591689830784482716632859733378379028144141249744855316055313995 : Int) = (128851519497702929750535271365520444266156505123187612971607140020724737237844575077527359162415136 : Int) * 3420030823541156192367609 * 5133688763170698195042239969734291380870049738221430009964590223277522099555 := rfl
  have hBridge23 : ((q11EdgeS002G011082P04LogY ^ 2) * q11EdgeS002G011082P04LogH2) = N3.frac (128851519497702929750535271365520444266156505123187612971607140020724737237844575077527359162415136) (17557373808510662501352761557204612696591689830784482716632859733378379028144141249744855316055313995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17557373808510662501352761557204612696591689830784482716632859733378379028144141249744855316055313995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17557373808510662501352761557204612696591689830784482716632859733378379028144141249744855316055313995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17557373808510662501352761557204612696591689830784482716632859733378379028144141249744855316055313995 + (128851519497702929750535271365520444266156505123187612971607140020724737237844575077527359162415136 : Int) * 3) * (17557373808510662501352761557204612696591689830784482716632859733378379028144141249744855316055313995 : Int) = (5981309455667923763534789123767058009796719782051348518515893717813517746619224991659145797847519801 : Int) * 3 * 17557373808510662501352761557204612696591689830784482716632859733378379028144141249744855316055313995 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G011082P04LogY ^ 2) * q11EdgeS002G011082P04LogH2)) = N3.frac (5981309455667923763534789123767058009796719782051348518515893717813517746619224991659145797847519801) (17557373808510662501352761557204612696591689830784482716632859733378379028144141249744855316055313995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17557373808510662501352761557204612696591689830784482716632859733378379028144141249744855316055313995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17557373808510662501352761557204612696591689830784482716632859733378379028144141249744855316055313995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5981309455667923763534789123767058009796719782051348518515893717813517746619224991659145797847519801 : Int) * 17557373808510662501352761557204612696591689830784482716632859733378379028144141249744855316055313995 = (5981309455667923763534789123767058009796719782051348518515893717813517746619224991659145797847519801 : Int) * 17557373808510662501352761557204612696591689830784482716632859733378379028144141249744855316055313995 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G011082P04LogY ^ 2) * q11EdgeS002G011082P04LogH2)) = q11EdgeS002G011082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082P04LogY ^ 2) 1 4 q11EdgeS002G011082P04LogH2 q11EdgeS002G011082P04LogH1 q11EdgeS002G011082P04LogH2_exact hBridge32
theorem q11EdgeS002G011082P04LogH0_exact : hsum (q11EdgeS002G011082P04LogY ^ 2) 0 6 = q11EdgeS002G011082P04LogH0 := by
  have hBridge1 : q11EdgeS002G011082P04LogY = N3.frac (-349690720949) (1849332534603) := rfl
  have hInt2 : (1849332534603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849332534603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3420030823541156192367609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349690720949 : Int) * (-349690720949 : Int) * (3420030823541156192367609 : Int) = (122283600317831387460601 : Int) * 1849332534603 * 1849332534603 := rfl
  have hBridge6 : (q11EdgeS002G011082P04LogY * q11EdgeS002G011082P04LogY) = N3.frac (122283600317831387460601) (3420030823541156192367609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P04LogY ^ 2) = (q11EdgeS002G011082P04LogY * q11EdgeS002G011082P04LogY) := pow_two q11EdgeS002G011082P04LogY
  have hBridge8 : (q11EdgeS002G011082P04LogY ^ 2) = N3.frac (122283600317831387460601) (3420030823541156192367609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P04LogH0 = N3.frac (60778175660394809042421870737871009382775416242443261881897871483641880479968298160989560157223985493834031232274444417248356) (60046759605540647036965139660811304564561351961943425877448984609417324540393615384723782908563667130948174585778284962387955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082P04LogH1 = N3.frac (5981309455667923763534789123767058009796719782051348518515893717813517746619224991659145797847519801) (17557373808510662501352761557204612696591689830784482716632859733378379028144141249744855316055313995) := rfl
  have hInt19 : (3420030823541156192367609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17557373808510662501352761557204612696591689830784482716632859733378379028144141249744855316055313995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60046759605540647036965139660811304564561351961943425877448984609417324540393615384723782908563667130948174585778284962387955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122283600317831387460601 : Int) * (5981309455667923763534789123767058009796719782051348518515893717813517746619224991659145797847519801 : Int) * (60046759605540647036965139660811304564561351961943425877448984609417324540393615384723782908563667130948174585778284962387955 : Int) = (731416054854162005456731077059704818214064280499836004448886874224555939574682776265777248660318362885856646496159454860401 : Int) * 3420030823541156192367609 * 17557373808510662501352761557204612696591689830784482716632859733378379028144141249744855316055313995 := rfl
  have hBridge23 : ((q11EdgeS002G011082P04LogY ^ 2) * q11EdgeS002G011082P04LogH1) = N3.frac (731416054854162005456731077059704818214064280499836004448886874224555939574682776265777248660318362885856646496159454860401) (60046759605540647036965139660811304564561351961943425877448984609417324540393615384723782908563667130948174585778284962387955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60046759605540647036965139660811304564561351961943425877448984609417324540393615384723782908563667130948174585778284962387955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (60046759605540647036965139660811304564561351961943425877448984609417324540393615384723782908563667130948174585778284962387955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 60046759605540647036965139660811304564561351961943425877448984609417324540393615384723782908563667130948174585778284962387955 + (731416054854162005456731077059704818214064280499836004448886874224555939574682776265777248660318362885856646496159454860401 : Int) * 1) * (60046759605540647036965139660811304564561351961943425877448984609417324540393615384723782908563667130948174585778284962387955 : Int) = (60778175660394809042421870737871009382775416242443261881897871483641880479968298160989560157223985493834031232274444417248356 : Int) * 1 * 60046759605540647036965139660811304564561351961943425877448984609417324540393615384723782908563667130948174585778284962387955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G011082P04LogY ^ 2) * q11EdgeS002G011082P04LogH1)) = N3.frac (60778175660394809042421870737871009382775416242443261881897871483641880479968298160989560157223985493834031232274444417248356) (60046759605540647036965139660811304564561351961943425877448984609417324540393615384723782908563667130948174585778284962387955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (60046759605540647036965139660811304564561351961943425877448984609417324540393615384723782908563667130948174585778284962387955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (60046759605540647036965139660811304564561351961943425877448984609417324540393615384723782908563667130948174585778284962387955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (60778175660394809042421870737871009382775416242443261881897871483641880479968298160989560157223985493834031232274444417248356 : Int) * 60046759605540647036965139660811304564561351961943425877448984609417324540393615384723782908563667130948174585778284962387955 = (60778175660394809042421870737871009382775416242443261881897871483641880479968298160989560157223985493834031232274444417248356 : Int) * 60046759605540647036965139660811304564561351961943425877448984609417324540393615384723782908563667130948174585778284962387955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G011082P04LogY ^ 2) * q11EdgeS002G011082P04LogH1)) = q11EdgeS002G011082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082P04LogY ^ 2) 0 5 q11EdgeS002G011082P04LogH1 q11EdgeS002G011082P04LogH0 q11EdgeS002G011082P04LogH1_exact hBridge32
theorem q11EdgeS002G011082P04LogP0_exact : (q11EdgeS002G011082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G011082P04LogP0 := by
  have hBridge1 : q11EdgeS002G011082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G011082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G011082P04LogP1_exact : (q11EdgeS002G011082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G011082P04LogP1 := by
  have hBridge1 : q11EdgeS002G011082P04LogP1 = N3.frac (122283600317831387460601) (3420030823541156192367609) := rfl
  have hBridge2 : q11EdgeS002G011082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G011082P04LogY = N3.frac (-349690720949) (1849332534603) := rfl
  have hInt4 : (1849332534603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1849332534603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3420030823541156192367609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-349690720949 : Int) * (-349690720949 : Int) * (3420030823541156192367609 : Int) = (122283600317831387460601 : Int) * 1849332534603 * 1849332534603 := rfl
  have hBridge8 : (q11EdgeS002G011082P04LogY * q11EdgeS002G011082P04LogY) = N3.frac (122283600317831387460601) (3420030823541156192367609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P04LogY ^ 2) = (q11EdgeS002G011082P04LogY * q11EdgeS002G011082P04LogY) := pow_two q11EdgeS002G011082P04LogY
  have hBridge10 : (q11EdgeS002G011082P04LogY ^ 2) = N3.frac (122283600317831387460601) (3420030823541156192367609) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3420030823541156192367609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3420030823541156192367609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (122283600317831387460601 : Int) * (3420030823541156192367609 : Int) = (122283600317831387460601 : Int) * 1 * 3420030823541156192367609 := rfl
  have hBridge15 : (q11EdgeS002G011082P04LogP0 * (q11EdgeS002G011082P04LogY ^ 2)) = N3.frac (122283600317831387460601) (3420030823541156192367609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3420030823541156192367609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3420030823541156192367609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (122283600317831387460601 : Int) * 3420030823541156192367609 = (122283600317831387460601 : Int) * 3420030823541156192367609 := rfl
  have hBridge19 : (q11EdgeS002G011082P04LogP0 * (q11EdgeS002G011082P04LogY ^ 2)) = q11EdgeS002G011082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P04LogY ^ 2) 0 q11EdgeS002G011082P04LogP0 q11EdgeS002G011082P04LogP1 q11EdgeS002G011082P04LogP0_exact hBridge19
theorem q11EdgeS002G011082P04LogP2_exact : (q11EdgeS002G011082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G011082P04LogP2 := by
  have hBridge1 : q11EdgeS002G011082P04LogP2 = N3.frac (14953278906691132604371087742330678579327281201) (11696610833971599045201930278162222637304992376881) := rfl
  have hBridge2 : q11EdgeS002G011082P04LogP1 = N3.frac (122283600317831387460601) (3420030823541156192367609) := rfl
  have hBridge3 : q11EdgeS002G011082P04LogY = N3.frac (-349690720949) (1849332534603) := rfl
  have hInt4 : (1849332534603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1849332534603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3420030823541156192367609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-349690720949 : Int) * (-349690720949 : Int) * (3420030823541156192367609 : Int) = (122283600317831387460601 : Int) * 1849332534603 * 1849332534603 := rfl
  have hBridge8 : (q11EdgeS002G011082P04LogY * q11EdgeS002G011082P04LogY) = N3.frac (122283600317831387460601) (3420030823541156192367609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P04LogY ^ 2) = (q11EdgeS002G011082P04LogY * q11EdgeS002G011082P04LogY) := pow_two q11EdgeS002G011082P04LogY
  have hBridge10 : (q11EdgeS002G011082P04LogY ^ 2) = N3.frac (122283600317831387460601) (3420030823541156192367609) := hBridge9.trans hBridge8
  have hInt11 : (3420030823541156192367609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3420030823541156192367609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11696610833971599045201930278162222637304992376881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (122283600317831387460601 : Int) * (122283600317831387460601 : Int) * (11696610833971599045201930278162222637304992376881 : Int) = (14953278906691132604371087742330678579327281201 : Int) * 3420030823541156192367609 * 3420030823541156192367609 := rfl
  have hBridge15 : (q11EdgeS002G011082P04LogP1 * (q11EdgeS002G011082P04LogY ^ 2)) = N3.frac (14953278906691132604371087742330678579327281201) (11696610833971599045201930278162222637304992376881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11696610833971599045201930278162222637304992376881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11696610833971599045201930278162222637304992376881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14953278906691132604371087742330678579327281201 : Int) * 11696610833971599045201930278162222637304992376881 = (14953278906691132604371087742330678579327281201 : Int) * 11696610833971599045201930278162222637304992376881 := rfl
  have hBridge19 : (q11EdgeS002G011082P04LogP1 * (q11EdgeS002G011082P04LogY ^ 2)) = q11EdgeS002G011082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P04LogY ^ 2) 1 q11EdgeS002G011082P04LogP1 q11EdgeS002G011082P04LogP2 q11EdgeS002G011082P04LogP1_exact hBridge19
theorem q11EdgeS002G011082P04LogP3_exact : (q11EdgeS002G011082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G011082P04LogP3 := by
  have hBridge1 : q11EdgeS002G011082P04LogP3 = N3.frac (1828540781266877164938853818997095215672611094194635795369580835461801) (40002769583148297623705765997929543227558829128998155921802001739824847529) := rfl
  have hBridge2 : q11EdgeS002G011082P04LogP2 = N3.frac (14953278906691132604371087742330678579327281201) (11696610833971599045201930278162222637304992376881) := rfl
  have hBridge3 : q11EdgeS002G011082P04LogY = N3.frac (-349690720949) (1849332534603) := rfl
  have hInt4 : (1849332534603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1849332534603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3420030823541156192367609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-349690720949 : Int) * (-349690720949 : Int) * (3420030823541156192367609 : Int) = (122283600317831387460601 : Int) * 1849332534603 * 1849332534603 := rfl
  have hBridge8 : (q11EdgeS002G011082P04LogY * q11EdgeS002G011082P04LogY) = N3.frac (122283600317831387460601) (3420030823541156192367609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P04LogY ^ 2) = (q11EdgeS002G011082P04LogY * q11EdgeS002G011082P04LogY) := pow_two q11EdgeS002G011082P04LogY
  have hBridge10 : (q11EdgeS002G011082P04LogY ^ 2) = N3.frac (122283600317831387460601) (3420030823541156192367609) := hBridge9.trans hBridge8
  have hInt11 : (11696610833971599045201930278162222637304992376881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3420030823541156192367609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40002769583148297623705765997929543227558829128998155921802001739824847529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14953278906691132604371087742330678579327281201 : Int) * (122283600317831387460601 : Int) * (40002769583148297623705765997929543227558829128998155921802001739824847529 : Int) = (1828540781266877164938853818997095215672611094194635795369580835461801 : Int) * 11696610833971599045201930278162222637304992376881 * 3420030823541156192367609 := rfl
  have hBridge15 : (q11EdgeS002G011082P04LogP2 * (q11EdgeS002G011082P04LogY ^ 2)) = N3.frac (1828540781266877164938853818997095215672611094194635795369580835461801) (40002769583148297623705765997929543227558829128998155921802001739824847529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40002769583148297623705765997929543227558829128998155921802001739824847529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40002769583148297623705765997929543227558829128998155921802001739824847529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1828540781266877164938853818997095215672611094194635795369580835461801 : Int) * 40002769583148297623705765997929543227558829128998155921802001739824847529 = (1828540781266877164938853818997095215672611094194635795369580835461801 : Int) * 40002769583148297623705765997929543227558829128998155921802001739824847529 := rfl
  have hBridge19 : (q11EdgeS002G011082P04LogP2 * (q11EdgeS002G011082P04LogY ^ 2)) = q11EdgeS002G011082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P04LogY ^ 2) 2 q11EdgeS002G011082P04LogP2 q11EdgeS002G011082P04LogP3 q11EdgeS002G011082P04LogP2_exact hBridge19
theorem q11EdgeS002G011082P04LogP4_exact : (q11EdgeS002G011082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G011082P04LogP4 := by
  have hBridge1 : q11EdgeS002G011082P04LogP4 = N3.frac (223600550061293954024859723744161761045318035250230341160144760450582185290067299742528002401) (136810705001381785724826713432763215817597583097021943246489816104247109310214087660349521943288161) := rfl
  have hBridge2 : q11EdgeS002G011082P04LogP3 = N3.frac (1828540781266877164938853818997095215672611094194635795369580835461801) (40002769583148297623705765997929543227558829128998155921802001739824847529) := rfl
  have hBridge3 : q11EdgeS002G011082P04LogY = N3.frac (-349690720949) (1849332534603) := rfl
  have hInt4 : (1849332534603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1849332534603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3420030823541156192367609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-349690720949 : Int) * (-349690720949 : Int) * (3420030823541156192367609 : Int) = (122283600317831387460601 : Int) * 1849332534603 * 1849332534603 := rfl
  have hBridge8 : (q11EdgeS002G011082P04LogY * q11EdgeS002G011082P04LogY) = N3.frac (122283600317831387460601) (3420030823541156192367609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P04LogY ^ 2) = (q11EdgeS002G011082P04LogY * q11EdgeS002G011082P04LogY) := pow_two q11EdgeS002G011082P04LogY
  have hBridge10 : (q11EdgeS002G011082P04LogY ^ 2) = N3.frac (122283600317831387460601) (3420030823541156192367609) := hBridge9.trans hBridge8
  have hInt11 : (40002769583148297623705765997929543227558829128998155921802001739824847529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3420030823541156192367609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (136810705001381785724826713432763215817597583097021943246489816104247109310214087660349521943288161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1828540781266877164938853818997095215672611094194635795369580835461801 : Int) * (122283600317831387460601 : Int) * (136810705001381785724826713432763215817597583097021943246489816104247109310214087660349521943288161 : Int) = (223600550061293954024859723744161761045318035250230341160144760450582185290067299742528002401 : Int) * 40002769583148297623705765997929543227558829128998155921802001739824847529 * 3420030823541156192367609 := rfl
  have hBridge15 : (q11EdgeS002G011082P04LogP3 * (q11EdgeS002G011082P04LogY ^ 2)) = N3.frac (223600550061293954024859723744161761045318035250230341160144760450582185290067299742528002401) (136810705001381785724826713432763215817597583097021943246489816104247109310214087660349521943288161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (136810705001381785724826713432763215817597583097021943246489816104247109310214087660349521943288161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (136810705001381785724826713432763215817597583097021943246489816104247109310214087660349521943288161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (223600550061293954024859723744161761045318035250230341160144760450582185290067299742528002401 : Int) * 136810705001381785724826713432763215817597583097021943246489816104247109310214087660349521943288161 = (223600550061293954024859723744161761045318035250230341160144760450582185290067299742528002401 : Int) * 136810705001381785724826713432763215817597583097021943246489816104247109310214087660349521943288161 := rfl
  have hBridge19 : (q11EdgeS002G011082P04LogP3 * (q11EdgeS002G011082P04LogY ^ 2)) = q11EdgeS002G011082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P04LogY ^ 2) 3 q11EdgeS002G011082P04LogP3 q11EdgeS002G011082P04LogP4 q11EdgeS002G011082P04LogP3_exact hBridge19
theorem q11EdgeS002G011082P04LogP5_exact : (q11EdgeS002G011082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G011082P04LogP5 := by
  have hBridge1 : q11EdgeS002G011082P04LogP5 = N3.frac (27342680294542518419328965895659034118809431777005719245220811583738155416631591371327089561705629818157300620903001) (467896828095121924963364724629698477126452093209948773071031048904550580834235964036808697988807795825570191577493129577049) := rfl
  have hBridge2 : q11EdgeS002G011082P04LogP4 = N3.frac (223600550061293954024859723744161761045318035250230341160144760450582185290067299742528002401) (136810705001381785724826713432763215817597583097021943246489816104247109310214087660349521943288161) := rfl
  have hBridge3 : q11EdgeS002G011082P04LogY = N3.frac (-349690720949) (1849332534603) := rfl
  have hInt4 : (1849332534603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1849332534603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3420030823541156192367609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-349690720949 : Int) * (-349690720949 : Int) * (3420030823541156192367609 : Int) = (122283600317831387460601 : Int) * 1849332534603 * 1849332534603 := rfl
  have hBridge8 : (q11EdgeS002G011082P04LogY * q11EdgeS002G011082P04LogY) = N3.frac (122283600317831387460601) (3420030823541156192367609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P04LogY ^ 2) = (q11EdgeS002G011082P04LogY * q11EdgeS002G011082P04LogY) := pow_two q11EdgeS002G011082P04LogY
  have hBridge10 : (q11EdgeS002G011082P04LogY ^ 2) = N3.frac (122283600317831387460601) (3420030823541156192367609) := hBridge9.trans hBridge8
  have hInt11 : (136810705001381785724826713432763215817597583097021943246489816104247109310214087660349521943288161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3420030823541156192367609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (467896828095121924963364724629698477126452093209948773071031048904550580834235964036808697988807795825570191577493129577049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (223600550061293954024859723744161761045318035250230341160144760450582185290067299742528002401 : Int) * (122283600317831387460601 : Int) * (467896828095121924963364724629698477126452093209948773071031048904550580834235964036808697988807795825570191577493129577049 : Int) = (27342680294542518419328965895659034118809431777005719245220811583738155416631591371327089561705629818157300620903001 : Int) * 136810705001381785724826713432763215817597583097021943246489816104247109310214087660349521943288161 * 3420030823541156192367609 := rfl
  have hBridge15 : (q11EdgeS002G011082P04LogP4 * (q11EdgeS002G011082P04LogY ^ 2)) = N3.frac (27342680294542518419328965895659034118809431777005719245220811583738155416631591371327089561705629818157300620903001) (467896828095121924963364724629698477126452093209948773071031048904550580834235964036808697988807795825570191577493129577049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (467896828095121924963364724629698477126452093209948773071031048904550580834235964036808697988807795825570191577493129577049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (467896828095121924963364724629698477126452093209948773071031048904550580834235964036808697988807795825570191577493129577049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27342680294542518419328965895659034118809431777005719245220811583738155416631591371327089561705629818157300620903001 : Int) * 467896828095121924963364724629698477126452093209948773071031048904550580834235964036808697988807795825570191577493129577049 = (27342680294542518419328965895659034118809431777005719245220811583738155416631591371327089561705629818157300620903001 : Int) * 467896828095121924963364724629698477126452093209948773071031048904550580834235964036808697988807795825570191577493129577049 := rfl
  have hBridge19 : (q11EdgeS002G011082P04LogP4 * (q11EdgeS002G011082P04LogY ^ 2)) = q11EdgeS002G011082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P04LogY ^ 2) 4 q11EdgeS002G011082P04LogP4 q11EdgeS002G011082P04LogP5 q11EdgeS002G011082P04LogP4_exact hBridge19
theorem q11EdgeS002G011082P04LogP6_exact : (q11EdgeS002G011082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G011082P04LogP6 := by
  have hBridge1 : q11EdgeS002G011082P04LogP6 = N3.frac (3343561388756081520287938580033362430925194145214627834420229175942938058698326483785772965749835077726371276230921653474232823580930163601) (1600221574322454625230638383792579922570220408457242558863861417726590737874461067313401505673721762085849280812888202342669220845016079308097405841) := rfl
  have hBridge2 : q11EdgeS002G011082P04LogP5 = N3.frac (27342680294542518419328965895659034118809431777005719245220811583738155416631591371327089561705629818157300620903001) (467896828095121924963364724629698477126452093209948773071031048904550580834235964036808697988807795825570191577493129577049) := rfl
  have hBridge3 : q11EdgeS002G011082P04LogY = N3.frac (-349690720949) (1849332534603) := rfl
  have hInt4 : (1849332534603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1849332534603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3420030823541156192367609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-349690720949 : Int) * (-349690720949 : Int) * (3420030823541156192367609 : Int) = (122283600317831387460601 : Int) * 1849332534603 * 1849332534603 := rfl
  have hBridge8 : (q11EdgeS002G011082P04LogY * q11EdgeS002G011082P04LogY) = N3.frac (122283600317831387460601) (3420030823541156192367609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P04LogY ^ 2) = (q11EdgeS002G011082P04LogY * q11EdgeS002G011082P04LogY) := pow_two q11EdgeS002G011082P04LogY
  have hBridge10 : (q11EdgeS002G011082P04LogY ^ 2) = N3.frac (122283600317831387460601) (3420030823541156192367609) := hBridge9.trans hBridge8
  have hInt11 : (467896828095121924963364724629698477126452093209948773071031048904550580834235964036808697988807795825570191577493129577049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3420030823541156192367609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1600221574322454625230638383792579922570220408457242558863861417726590737874461067313401505673721762085849280812888202342669220845016079308097405841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27342680294542518419328965895659034118809431777005719245220811583738155416631591371327089561705629818157300620903001 : Int) * (122283600317831387460601 : Int) * (1600221574322454625230638383792579922570220408457242558863861417726590737874461067313401505673721762085849280812888202342669220845016079308097405841 : Int) = (3343561388756081520287938580033362430925194145214627834420229175942938058698326483785772965749835077726371276230921653474232823580930163601 : Int) * 467896828095121924963364724629698477126452093209948773071031048904550580834235964036808697988807795825570191577493129577049 * 3420030823541156192367609 := rfl
  have hBridge15 : (q11EdgeS002G011082P04LogP5 * (q11EdgeS002G011082P04LogY ^ 2)) = N3.frac (3343561388756081520287938580033362430925194145214627834420229175942938058698326483785772965749835077726371276230921653474232823580930163601) (1600221574322454625230638383792579922570220408457242558863861417726590737874461067313401505673721762085849280812888202342669220845016079308097405841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1600221574322454625230638383792579922570220408457242558863861417726590737874461067313401505673721762085849280812888202342669220845016079308097405841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1600221574322454625230638383792579922570220408457242558863861417726590737874461067313401505673721762085849280812888202342669220845016079308097405841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3343561388756081520287938580033362430925194145214627834420229175942938058698326483785772965749835077726371276230921653474232823580930163601 : Int) * 1600221574322454625230638383792579922570220408457242558863861417726590737874461067313401505673721762085849280812888202342669220845016079308097405841 = (3343561388756081520287938580033362430925194145214627834420229175942938058698326483785772965749835077726371276230921653474232823580930163601 : Int) * 1600221574322454625230638383792579922570220408457242558863861417726590737874461067313401505673721762085849280812888202342669220845016079308097405841 := rfl
  have hBridge19 : (q11EdgeS002G011082P04LogP5 * (q11EdgeS002G011082P04LogY ^ 2)) = q11EdgeS002G011082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P04LogY ^ 2) 5 q11EdgeS002G011082P04LogP5 q11EdgeS002G011082P04LogP6 q11EdgeS002G011082P04LogP5_exact hBridge19
def q11EdgeS002G011082P04LogPositive : QI := ⟨((551684006555 : Rat) / 549755813888), ((551684007457 : Rat) / 549755813888)⟩
theorem q11EdgeS002G011082P04LogPositive_exact : logPos q11EdgeS002G011082P04LogArgument q11EdgeS002G011082P04LogK = q11EdgeS002G011082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G011082P04LogArgument q11EdgeS002G011082P04LogK q11EdgeS002G011082P04LogDown q11EdgeS002G011082P04LogUp q11EdgeS002G011082P04LogY q11EdgeS002G011082P04LogH0 q11EdgeS002G011082P04LogP6 q11EdgeS002G011082P04LogPositive
    q11EdgeS002G011082P04LogDown_exact q11EdgeS002G011082P04LogUp_exact q11EdgeS002G011082P04LogY_exact q11EdgeS002G011082P04LogH0_exact q11EdgeS002G011082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P04LogDown = N3.frac (749820906827) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G011082P04LogUp = N3.frac (187455226707) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G011082P04LogY = N3.frac (-349690720949) (1849332534603) := rfl
  have hBridge7 : q11EdgeS002G011082P04LogH0 = N3.frac (60778175660394809042421870737871009382775416242443261881897871483641880479968298160989560157223985493834031232274444417248356) (60046759605540647036965139660811304564561351961943425877448984609417324540393615384723782908563667130948174585778284962387955) := rfl
  have hBridge8 : q11EdgeS002G011082P04LogP6 = N3.frac (3343561388756081520287938580033362430925194145214627834420229175942938058698326483785772965749835077726371276230921653474232823580930163601) (1600221574322454625230638383792579922570220408457242558863861417726590737874461067313401505673721762085849280812888202342669220845016079308097405841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (749820906827 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 749820906826 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G011082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1849332534603 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1849332534602 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-349690720949 : Int) * 1 < (0 : Int) * 1849332534603 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 349690720948 rfl
  have hBridge16 : q11EdgeS002G011082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G011082P04LogY) = N3.frac (349690720949) (1849332534603) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-349690720949) (1849332534603))
  have hInt18 : (1849332534603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (60046759605540647036965139660811304564561351961943425877448984609417324540393615384723782908563667130948174585778284962387955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (111046426136011521267011343561882049581695228274677202575635789967562478775265156794709968413348377929472788809353505366891317343547906865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-349690720949 : Int) * (60778175660394809042421870737871009382775416242443261881897871483641880479968298160989560157223985493834031232274444417248356 : Int) * (111046426136011521267011343561882049581695228274677202575635789967562478775265156794709968413348377929472788809353505366891317343547906865 : Int) = (-21253564064648424960021688303331399868429078808373548820708077171503277445170204336581030158642061277813940175765033345296005780425009844 : Int) * 1849332534603 * 60046759605540647036965139660811304564561351961943425877448984609417324540393615384723782908563667130948174585778284962387955 := rfl
  have hBridge22 : (q11EdgeS002G011082P04LogY * q11EdgeS002G011082P04LogH0) = N3.frac (-21253564064648424960021688303331399868429078808373548820708077171503277445170204336581030158642061277813940175765033345296005780425009844) (111046426136011521267011343561882049581695228274677202575635789967562478775265156794709968413348377929472788809353505366891317343547906865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (111046426136011521267011343561882049581695228274677202575635789967562478775265156794709968413348377929472788809353505366891317343547906865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (111046426136011521267011343561882049581695228274677202575635789967562478775265156794709968413348377929472788809353505366891317343547906865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-21253564064648424960021688303331399868429078808373548820708077171503277445170204336581030158642061277813940175765033345296005780425009844 : Int) * (111046426136011521267011343561882049581695228274677202575635789967562478775265156794709968413348377929472788809353505366891317343547906865 : Int) = (-42507128129296849920043376606662799736858157616747097641416154343006554890340408673162060317284122555627880351530066690592011560850019688 : Int) * 1 * 111046426136011521267011343561882049581695228274677202575635789967562478775265156794709968413348377929472788809353505366891317343547906865 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G011082P04LogY * q11EdgeS002G011082P04LogH0)) = N3.frac (-42507128129296849920043376606662799736858157616747097641416154343006554890340408673162060317284122555627880351530066690592011560850019688) (111046426136011521267011343561882049581695228274677202575635789967562478775265156794709968413348377929472788809353505366891317343547906865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1849332534603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1600221574322454625230638383792579922570220408457242558863861417726590737874461067313401505673721762085849280812888202342669220845016079308097405841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2959341819968147954494236955750871304031235194220590318336066259664057003343441074437337402236980351410422998565543235427244792521748747387133438085545666816123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (349690720949 : Int) * (3343561388756081520287938580033362430925194145214627834420229175942938058698326483785772965749835077726371276230921653474232823580930163601 : Int) * (2959341819968147954494236955750871304031235194220590318336066259664057003343441074437337402236980351410422998565543235427244792521748747387133438085545666816123 : Int) = (1169212392571353809137705212120897844942842353727897005759132537965290176631468268614827107262293712707984223334836220410139626672695396757654207977349 : Int) * 1849332534603 * 1600221574322454625230638383792579922570220408457242558863861417726590737874461067313401505673721762085849280812888202342669220845016079308097405841 := rfl
  have hBridge32 : ((-q11EdgeS002G011082P04LogY) * q11EdgeS002G011082P04LogP6) = N3.frac (1169212392571353809137705212120897844942842353727897005759132537965290176631468268614827107262293712707984223334836220410139626672695396757654207977349) (2959341819968147954494236955750871304031235194220590318336066259664057003343441074437337402236980351410422998565543235427244792521748747387133438085545666816123) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1849332534603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1849332534603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3420030823541156192367609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-349690720949 : Int) * (-349690720949 : Int) * (3420030823541156192367609 : Int) = (122283600317831387460601 : Int) * 1849332534603 * 1849332534603 := rfl
  have hBridge37 : (q11EdgeS002G011082P04LogY * q11EdgeS002G011082P04LogY) = N3.frac (122283600317831387460601) (3420030823541156192367609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G011082P04LogY ^ 2) = (q11EdgeS002G011082P04LogY * q11EdgeS002G011082P04LogY) := pow_two q11EdgeS002G011082P04LogY
  have hBridge39 : (q11EdgeS002G011082P04LogY ^ 2) = N3.frac (122283600317831387460601) (3420030823541156192367609) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3420030823541156192367609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3420030823541156192367609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3420030823541156192367609 - (122283600317831387460601 : Int) * 1) * (3420030823541156192367609 : Int) = (3297747223223324804907008 : Int) * 1 * 3420030823541156192367609 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G011082P04LogY ^ 2)) = N3.frac (3297747223223324804907008) (3420030823541156192367609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2959341819968147954494236955750871304031235194220590318336066259664057003343441074437337402236980351410422998565543235427244792521748747387133438085545666816123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3420030823541156192367609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2853530208614852228623927378801278977997406332237613315982206315795098721431743652666650956081097927651586199991553667809498374786999240745813372634075943141376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3297747223223324804907008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1169212392571353809137705212120897844942842353727897005759132537965290176631468268614827107262293712707984223334836220410139626672695396757654207977349 : Int) * 3420030823541156192367609 * (2853530208614852228623927378801278977997406332237613315982206315795098721431743652666650956081097927651586199991553667809498374786999240745813372634075943141376 : Int) = (1169212392571353809137705212120897844942842353727897005759132537965290176631468268614827107262293712707984223334836220410139626672695396757654207977349 : Int) * 2959341819968147954494236955750871304031235194220590318336066259664057003343441074437337402236980351410422998565543235427244792521748747387133438085545666816123 * (3297747223223324804907008 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G011082P04LogY) * q11EdgeS002G011082P04LogP6) / ((1 : Rat) - (q11EdgeS002G011082P04LogY ^ 2))) = N3.frac (1169212392571353809137705212120897844942842353727897005759132537965290176631468268614827107262293712707984223334836220410139626672695396757654207977349) (2853530208614852228623927378801278977997406332237613315982206315795098721431743652666650956081097927651586199991553667809498374786999240745813372634075943141376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2853530208614852228623927378801278977997406332237613315982206315795098721431743652666650956081097927651586199991553667809498374786999240745813372634075943141376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1426765104307426114311963689400639488998703166118806657991103157897549360715871826333325478040548963825793099995776833904749187393499620372906686317037971570688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1169212392571353809137705212120897844942842353727897005759132537965290176631468268614827107262293712707984223334836220410139626672695396757654207977349 : Int) * (1426765104307426114311963689400639488998703166118806657991103157897549360715871826333325478040548963825793099995776833904749187393499620372906686317037971570688 : Int) = (1169212392571353809137705212120897844942842353727897005759132537965290176631468268614827107262293712707984223334836220410139626672695396757654207977349 : Int) * 1 * 2853530208614852228623927378801278977997406332237613315982206315795098721431743652666650956081097927651586199991553667809498374786999240745813372634075943141376 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G011082P04LogY) * q11EdgeS002G011082P04LogP6) / ((1 : Rat) - (q11EdgeS002G011082P04LogY ^ 2)))) = N3.frac (1169212392571353809137705212120897844942842353727897005759132537965290176631468268614827107262293712707984223334836220410139626672695396757654207977349) (1426765104307426114311963689400639488998703166118806657991103157897549360715871826333325478040548963825793099995776833904749187393499620372906686317037971570688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G011082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G011082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G011082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G011082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((187455226707 : Int) * 1099511627776 - (749820906827 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G011082P04LogUp - q11EdgeS002G011082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (749820906827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (749820906827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (749820906827 : Int) = (1 : Int) * 1099511627776 * (749820906827 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G011082P04LogUp - q11EdgeS002G011082P04LogDown) / q11EdgeS002G011082P04LogDown) = N3.frac (1) (749820906827) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (111046426136011521267011343561882049581695228274677202575635789967562478775265156794709968413348377929472788809353505366891317343547906865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1426765104307426114311963689400639488998703166118806657991103157897549360715871826333325478040548963825793099995776833904749187393499620372906686317037971570688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (549304565158359054010106020419246203264500718955740563326574715790556503875610653138330309045611351072930343498374081053328437146497353843569074232059619054714880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-42507128129296849920043376606662799736858157616747097641416154343006554890340408673162060317284122555627880351530066690592011560850019688 : Int) * 1426765104307426114311963689400639488998703166118806657991103157897549360715871826333325478040548963825793099995776833904749187393499620372906686317037971570688 - (1169212392571353809137705212120897844942842353727897005759132537965290176631468268614827107262293712707984223334836220410139626672695396757654207977349 : Int) * 111046426136011521267011343561882049581695228274677202575635789967562478775265156794709968413348377929472788809353505366891317343547906865) * (549304565158359054010106020419246203264500718955740563326574715790556503875610653138330309045611351072930343498374081053328437146497353843569074232059619054714880 : Int) = (-210266646083526922934626058789027193367679137003152033929609401158232925640209352782936535874419293241334880297985957189832608002565286719423283300700163785039621 : Int) * 111046426136011521267011343561882049581695228274677202575635789967562478775265156794709968413348377929472788809353505366891317343547906865 * 1426765104307426114311963689400639488998703166118806657991103157897549360715871826333325478040548963825793099995776833904749187393499620372906686317037971570688 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G011082P04LogY * q11EdgeS002G011082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G011082P04LogY) * q11EdgeS002G011082P04LogP6) / ((1 : Rat) - (q11EdgeS002G011082P04LogY ^ 2))))) = N3.frac (-210266646083526922934626058789027193367679137003152033929609401158232925640209352782936535874419293241334880297985957189832608002565286719423283300700163785039621) (549304565158359054010106020419246203264500718955740563326574715790556503875610653138330309045611351072930343498374081053328437146497353843569074232059619054714880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G011082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (549304565158359054010106020419246203264500718955740563326574715790556503875610653138330309045611351072930343498374081053328437146497353843569074232059619054714880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (52385765567623048211107828180241222692918846030782753307969543055587435138283791841347723869858870608609232282483490090687602724694953331334025786596261888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-210266646083526922934626058789027193367679137003152033929609401158232925640209352782936535874419293241334880297985957189832608002565286719423283300700163785039621 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 549304565158359054010106020419246203264500718955740563326574715790556503875610653138330309045611351072930343498374081053328437146497353843569074232059619054714880) * (52385765567623048211107828180241222692918846030782753307969543055587435138283791841347723869858870608609232282483490090687602724694953331334025786596261888000000000000000000000 : Int) = (52569501412670113553815393116337119499833151683695112206328027647149278740700896442141361720590244246066719765814923552584629225242285413768943909553857447359645715488790995467 : Int) * 549304565158359054010106020419246203264500718955740563326574715790556503875610653138330309045611351072930343498374081053328437146497353843569074232059619054714880 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G011082P04LogY * q11EdgeS002G011082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G011082P04LogY) * q11EdgeS002G011082P04LogP6) / ((1 : Rat) - (q11EdgeS002G011082P04LogY ^ 2))))) + ((q11EdgeS002G011082P04LogK : Rat) * L2.lo)) = N3.frac (52569501412670113553815393116337119499833151683695112206328027647149278740700896442141361720590244246066719765814923552584629225242285413768943909553857447359645715488790995467) (52385765567623048211107828180241222692918846030782753307969543055587435138283791841347723869858870608609232282483490090687602724694953331334025786596261888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (111046426136011521267011343561882049581695228274677202575635789967562478775265156794709968413348377929472788809353505366891317343547906865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1426765104307426114311963689400639488998703166118806657991103157897549360715871826333325478040548963825793099995776833904749187393499620372906686317037971570688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (549304565158359054010106020419246203264500718955740563326574715790556503875610653138330309045611351072930343498374081053328437146497353843569074232059619054714880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-42507128129296849920043376606662799736858157616747097641416154343006554890340408673162060317284122555627880351530066690592011560850019688 : Int) * 1426765104307426114311963689400639488998703166118806657991103157897549360715871826333325478040548963825793099995776833904749187393499620372906686317037971570688 + (1169212392571353809137705212120897844942842353727897005759132537965290176631468268614827107262293712707984223334836220410139626672695396757654207977349 : Int) * 111046426136011521267011343561882049581695228274677202575635789967562478775265156794709968413348377929472788809353505366891317343547906865) * (549304565158359054010106020419246203264500718955740563326574715790556503875610653138330309045611351072930343498374081053328437146497353843569074232059619054714880 : Int) = (-210266645183233380654683625752994180034587796397163421559128706723700871406935916776705969041002420649368721512838105222008718286757774181447827797306423642480891 : Int) * 111046426136011521267011343561882049581695228274677202575635789967562478775265156794709968413348377929472788809353505366891317343547906865 * 1426765104307426114311963689400639488998703166118806657991103157897549360715871826333325478040548963825793099995776833904749187393499620372906686317037971570688 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G011082P04LogY * q11EdgeS002G011082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G011082P04LogY) * q11EdgeS002G011082P04LogP6) / ((1 : Rat) - (q11EdgeS002G011082P04LogY ^ 2))))) = N3.frac (-210266645183233380654683625752994180034587796397163421559128706723700871406935916776705969041002420649368721512838105222008718286757774181447827797306423642480891) (549304565158359054010106020419246203264500718955740563326574715790556503875610653138330309045611351072930343498374081053328437146497353843569074232059619054714880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (549304565158359054010106020419246203264500718955740563326574715790556503875610653138330309045611351072930343498374081053328437146497353843569074232059619054714880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (749820906827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (549304565158359054010106020419246203264500718955740563326574715790556503875610653138330309045611351072930343498374081053328437146497353843569074232059619054714880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-210266645183233380654683625752994180034587796397163421559128706723700871406935916776705969041002420649368721512838105222008718286757774181447827797306423642480891 : Int) * 749820906827 + (1 : Int) * 549304565158359054010106020419246203264500718955740563326574715790556503875610653138330309045611351072930343498374081053328437146497353843569074232059619054714880) * (549304565158359054010106020419246203264500718955740563326574715790556503875610653138330309045611351072930343498374081053328437146497353843569074232059619054714880 : Int) = (-210266645182500799634126545486670689928845506136433312397125773337431498963823767149042929580402216105152876198695282070713094989036800834872115761577380871987451 : Int) * 549304565158359054010106020419246203264500718955740563326574715790556503875610653138330309045611351072930343498374081053328437146497353843569074232059619054714880 * 749820906827 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G011082P04LogY * q11EdgeS002G011082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G011082P04LogY) * q11EdgeS002G011082P04LogP6) / ((1 : Rat) - (q11EdgeS002G011082P04LogY ^ 2))))) + ((q11EdgeS002G011082P04LogUp - q11EdgeS002G011082P04LogDown) / q11EdgeS002G011082P04LogDown)) = N3.frac (-210266645182500799634126545486670689928845506136433312397125773337431498963823767149042929580402216105152876198695282070713094989036800834872115761577380871987451) (549304565158359054010106020419246203264500718955740563326574715790556503875610653138330309045611351072930343498374081053328437146497353843569074232059619054714880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G011082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (549304565158359054010106020419246203264500718955740563326574715790556503875610653138330309045611351072930343498374081053328437146497353843569074232059619054714880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (52385765567623048211107828180241222692918846030782753307969543055587435138283791841347723869858870608609232282483490090687602724694953331334025786596261888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-210266645182500799634126545486670689928845506136433312397125773337431498963823767149042929580402216105152876198695282070713094989036800834872115761577380871987451 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 549304565158359054010106020419246203264500718955740563326574715790556503875610653138330309045611351072930343498374081053328437146497353843569074232059619054714880) * (52385765567623048211107828180241222692918846030782753307969543055587435138283791841347723869858870608609232282483490090687602724694953331334025786596261888000000000000000000000 : Int) = (52569501498598660774197904487250932284681731367719657297862892955788128743279511160146992147165742678460620133302058278275983376064470362371412821050570858761328392611299925493 : Int) * 549304565158359054010106020419246203264500718955740563326574715790556503875610653138330309045611351072930343498374081053328437146497353843569074232059619054714880 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G011082P04LogY * q11EdgeS002G011082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G011082P04LogY) * q11EdgeS002G011082P04LogP6) / ((1 : Rat) - (q11EdgeS002G011082P04LogY ^ 2))))) + ((q11EdgeS002G011082P04LogUp - q11EdgeS002G011082P04LogDown) / q11EdgeS002G011082P04LogDown)) + ((q11EdgeS002G011082P04LogK : Rat) * L2.hi)) = N3.frac (52569501498598660774197904487250932284681731367719657297862892955788128743279511160146992147165742678460620133302058278275983376064470362371412821050570858761328392611299925493) (52385765567623048211107828180241222692918846030782753307969543055587435138283791841347723869858870608609232282483490090687602724694953331334025786596261888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (52385765567623048211107828180241222692918846030782753307969543055587435138283791841347723869858870608609232282483490090687602724694953331334025786596261888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1103368013110 : Int) * 52385765567623048211107828180241222692918846030782753307969543055587435138283791841347723869858870608609232282483490090687602724694953331334025786596261888000000000000000000000 ≤ (52569501412670113553815393116337119499833151683695112206328027647149278740700896442141361720590244246066719765814923552584629225242285413768943909553857447359645715488790995467 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23154013930538849549146756829668756689151485005061796490528241843208570936589197596293266968491851285721396714972479387873995241273663255780770770486942251744762908172607291392 rfl
  have hInt115 : (52569501412670113553815393116337119499833151683695112206328027647149278740700896442141361720590244246066719765814923552584629225242285413768943909553857447359645715488790995467 : Int) * 1099511627776 < ((1103368013110 : Int)+1) * 52385765567623048211107828180241222692918846030782753307969543055587435138283791841347723869858870608609232282483490090687602724694953331334025786596261888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29231751637084198661961071350572466003767361025720956817441301212378864201694594245054456901367019322887835567511010702813607483421290075553255016109319636255237091827392708607 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G011082P04LogY * q11EdgeS002G011082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G011082P04LogY) * q11EdgeS002G011082P04LogP6) / ((1 : Rat) - (q11EdgeS002G011082P04LogY ^ 2))))) + ((q11EdgeS002G011082P04LogK : Rat) * L2.lo))) = N3.frac (1103368013110) 1099511627776 := root129_rdn_cert (1103368013110 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (52385765567623048211107828180241222692918846030782753307969543055587435138283791841347723869858870608609232282483490090687602724694953331334025786596261888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1103368014914 : Int)-1) * 52385765567623048211107828180241222692918846030782753307969543055587435138283791841347723869858870608609232282483490090687602724694953331334025786596261888000000000000000000000 < (52569501498598660774197904487250932284681731367719657297862892955788128743279511160146992147165742678460620133302058278275983376064470362371412821050570858761328392611299925493 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51055522215838207718008143526125759419943407835168255979856713866977482612434434303446660372901825432619680380355895218321064187100296072718520981860836296135992330155949293567 rfl
  have hInt119 : (52569501498598660774197904487250932284681731367719657297862892955788128743279511160146992147165742678460620133302058278275983376064470362371412821050570858761328392611299925493 : Int) * 1099511627776 ≤ (1103368014914 : Int) * 52385765567623048211107828180241222692918846030782753307969543055587435138283791841347723869858870608609232282483490090687602724694953331334025786596261888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1330243351784840493099684654115463272975438195614497328112829188609952525849357537901063496957045175989551902127594872366538537594657258615504804735425591864007669844050706432 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G011082P04LogY * q11EdgeS002G011082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G011082P04LogY) * q11EdgeS002G011082P04LogP6) / ((1 : Rat) - (q11EdgeS002G011082P04LogY ^ 2))))) + ((q11EdgeS002G011082P04LogUp - q11EdgeS002G011082P04LogDown) / q11EdgeS002G011082P04LogDown)) + ((q11EdgeS002G011082P04LogK : Rat) * L2.hi))) = N3.frac (1103368014914) 1099511627776 := root129_rup_cert (1103368014914 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G011082P04LogPositive.lo = N3.frac (551684006555) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G011082P04LogPositive.hi = N3.frac (551684007457) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1103368013110 : Int) * 549755813888 = (551684006555 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G011082P04LogY * q11EdgeS002G011082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G011082P04LogY) * q11EdgeS002G011082P04LogP6) / ((1 : Rat) - (q11EdgeS002G011082P04LogY ^ 2))))) + ((q11EdgeS002G011082P04LogK : Rat) * L2.lo))) = q11EdgeS002G011082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1103368014914 : Int) * 549755813888 = (551684007457 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G011082P04LogY * q11EdgeS002G011082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G011082P04LogY) * q11EdgeS002G011082P04LogP6) / ((1 : Rat) - (q11EdgeS002G011082P04LogY ^ 2))))) + ((q11EdgeS002G011082P04LogUp - q11EdgeS002G011082P04LogDown) / q11EdgeS002G011082P04LogDown)) + ((q11EdgeS002G011082P04LogK : Rat) * L2.hi))) = q11EdgeS002G011082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G011082P04LogValue : QI := ⟨((551684006555 : Rat) / 549755813888), ((551684007457 : Rat) / 549755813888)⟩
theorem q11EdgeS002G011082P04LogValue_exact : logI q11EdgeS002G011082P04LogArgument = q11EdgeS002G011082P04LogValue := by
  refine q11LogI082_exact q11EdgeS002G011082P04LogArgument q11EdgeS002G011082P04LogK q11EdgeS002G011082P04LogPositive q11EdgeS002G011082P04LogValue q11EdgeS002G011082P04LogK_exact q11EdgeS002G011082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P04LogArgument = N3.frac (16814317484880035924363465648151722403721) (6163984432618298222817103491618025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6163984432618298222817103491618025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6163984432618298222817103491618024999999 rfl
  have hInt7 : (0 : Int) * 6163984432618298222817103491618025000000 < (16814317484880035924363465648151722403721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16814317484880035924363465648151722403720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G011082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G011082P04LogPositive.lo = N3.frac (551684006555) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G011082P04LogPositive.hi = N3.frac (551684007457) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G011082P04LogValue.lo = N3.frac (551684006555) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G011082P04LogValue.hi = N3.frac (551684007457) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (551684006555 : Int) * 549755813888 = (551684006555 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G011082P04LogPositive.lo = q11EdgeS002G011082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (551684007457 : Int) * 549755813888 = (551684007457 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G011082P04LogPositive.hi = q11EdgeS002G011082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G011082P04AtanMagnitude : Rat := ((129058730882836543811 : Rat) / 12576226293750000000)
def q11EdgeS002G011082P04AtanReduced : Rat := ((12576226293750000000 : Rat) / 129058730882836543811)
def q11EdgeS002G011082P04AtanRatio : Rat := ((12576226293750000000 : Rat) / 129058730882836543811)
def q11EdgeS002G011082P04AtanDown : Rat := ((107142747715 : Rat) / 1099511627776)
def q11EdgeS002G011082P04AtanUp : Rat := ((26785686929 : Rat) / 274877906944)
def q11EdgeS002G011082P04AtanIndex : Nat := 0
theorem q11EdgeS002G011082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G011082P04AtanArgument = q11EdgeS002G011082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G011082P04AtanArgument = N3.frac (129058730882836543811) (12576226293750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12576226293750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12576226293749999999 rfl
  have hInt5 : (0 : Int) * 12576226293750000000 ≤ (129058730882836543811 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129058730882836543811 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G011082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G011082P04AtanMagnitude = N3.frac (129058730882836543811) (12576226293750000000) := rfl
  have hInt8 : (12576226293750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12576226293750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (129058730882836543811 : Int) * 12576226293750000000 = (129058730882836543811 : Int) * 12576226293750000000 := rfl
  have hBridge11 : q11EdgeS002G011082P04AtanArgument = q11EdgeS002G011082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G011082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G011082P04AtanMagnitude = q11EdgeS002G011082P04AtanReduced := by
  have hBridge1 : q11EdgeS002G011082P04AtanMagnitude = N3.frac (129058730882836543811) (12576226293750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12576226293750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12576226293749999999 rfl
  have hInt5 : (1 : Int) * 12576226293750000000 < (129058730882836543811 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116482504589086543810 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G011082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (12576226293750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (129058730882836543811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (129058730882836543811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 12576226293750000000 * (129058730882836543811 : Int) = (12576226293750000000 : Int) * 1 * (129058730882836543811 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G011082P04AtanMagnitude) = N3.frac (12576226293750000000) (129058730882836543811) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G011082P04AtanReduced = N3.frac (12576226293750000000) (129058730882836543811) := rfl
  have hInt14 : (129058730882836543811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (129058730882836543811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (12576226293750000000 : Int) * 129058730882836543811 = (12576226293750000000 : Int) * 129058730882836543811 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G011082P04AtanMagnitude) = q11EdgeS002G011082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G011082P04AtanIndex_exact : atIdx q11EdgeS002G011082P04AtanReduced = q11EdgeS002G011082P04AtanIndex := by
  have hBridge1 : q11EdgeS002G011082P04AtanReduced = N3.frac (12576226293750000000) (129058730882836543811) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (129058730882836543811 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129058730882836543810 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (12576226293750000000 : Int) * 8 < (1 : Int) * 129058730882836543811 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28448920532836543810 rfl
  have hBridge13 : q11EdgeS002G011082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G011082P04AtanIndex]
theorem q11EdgeS002G011082P04AtanRatio_exact : (q11EdgeS002G011082P04AtanReduced - (q11EdgeS002G011082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G011082P04AtanReduced * ((q11EdgeS002G011082P04AtanIndex : Rat) / 4)) = q11EdgeS002G011082P04AtanRatio := by
  have hBridge1 : q11EdgeS002G011082P04AtanReduced = N3.frac (12576226293750000000) (129058730882836543811) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G011082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G011082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G011082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G011082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (129058730882836543811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (129058730882836543811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((12576226293750000000 : Int) * 1 - (0 : Int) * 129058730882836543811) * (129058730882836543811 : Int) = (12576226293750000000 : Int) * 129058730882836543811 * 1 := rfl
  have hBridge16 : (q11EdgeS002G011082P04AtanReduced - ((q11EdgeS002G011082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (12576226293750000000) (129058730882836543811) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (129058730882836543811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12576226293750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 129058730882836543811 * 1 := rfl
  have hBridge22 : (q11EdgeS002G011082P04AtanReduced * ((q11EdgeS002G011082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G011082P04AtanReduced * ((q11EdgeS002G011082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (129058730882836543811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (129058730882836543811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (12576226293750000000 : Int) * 1 * (129058730882836543811 : Int) = (12576226293750000000 : Int) * 129058730882836543811 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G011082P04AtanReduced - ((q11EdgeS002G011082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G011082P04AtanReduced * ((q11EdgeS002G011082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (12576226293750000000) (129058730882836543811) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G011082P04AtanRatio = N3.frac (12576226293750000000) (129058730882836543811) := rfl
  have hInt35 : (129058730882836543811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (129058730882836543811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (12576226293750000000 : Int) * 129058730882836543811 = (12576226293750000000 : Int) * 129058730882836543811 := rfl
  have hBridge38 : ((q11EdgeS002G011082P04AtanReduced - ((q11EdgeS002G011082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G011082P04AtanReduced * ((q11EdgeS002G011082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G011082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G011082P04AtanDown_exact : rdn q11EdgeS002G011082P04AtanRatio = q11EdgeS002G011082P04AtanDown := by
  have hBridge1 : q11EdgeS002G011082P04AtanRatio = N3.frac (12576226293750000000) (129058730882836543811) := rfl
  have hInt2 : 0 < (129058730882836543811 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (107142747715 : Int) * 129058730882836543811 ≤ (12576226293750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 122558998075482358135 rfl
  have hInt4 : (12576226293750000000 : Int) * 1099511627776 < ((107142747715 : Int)+1) * 129058730882836543811 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6499732807354185675 rfl
  have hBridge5 : (rdn q11EdgeS002G011082P04AtanRatio) = N3.frac (107142747715) 1099511627776 := root129_rdn_cert (107142747715 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G011082P04AtanDown = N3.frac (107142747715) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (107142747715 : Int) * 1099511627776 = (107142747715 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G011082P04AtanRatio) = q11EdgeS002G011082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G011082P04AtanUp_exact : rup q11EdgeS002G011082P04AtanRatio = q11EdgeS002G011082P04AtanUp := by
  have hBridge1 : q11EdgeS002G011082P04AtanRatio = N3.frac (12576226293750000000) (129058730882836543811) := rfl
  have hInt2 : 0 < (129058730882836543811 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((107142747716 : Int)-1) * 129058730882836543811 < (12576226293750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122558998075482358134 rfl
  have hInt4 : (12576226293750000000 : Int) * 1099511627776 ≤ (107142747716 : Int) * 129058730882836543811 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6499732807354185676 rfl
  have hBridge5 : (rup q11EdgeS002G011082P04AtanRatio) = N3.frac (107142747716) 1099511627776 := root129_rup_cert (107142747716 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G011082P04AtanUp = N3.frac (26785686929) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (107142747716 : Int) * 274877906944 = (26785686929 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G011082P04AtanRatio) = q11EdgeS002G011082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G011082P04AtanH0 : Rat := ((1783867050963660298371982511610130198343796071455994575131501974994352603425308354448670445740197906685362536650835911407593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS002G011082P04AtanH1 : Rat := ((490620758572594545822344301247307412173089797130655883512518321310240997602685035677733689890138271 : Rat) / (693 * 2 ^ 320))
def q11EdgeS002G011082P04AtanH2 : Rat := ((1216181057849676276976366547185469165040932878559562547211251257022976960893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G011082P04AtanH3 : Rat := ((143628362376744366261085638129300616277588516802799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G011082P04AtanH4 : Rat := ((13194867900269639682276911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G011082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G011082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G011082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G011082P04AtanP1 : Rat := ((11479568387920137721225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G011082P04AtanP2 : Rat := ((131780490372935349562368111254171135815500625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G011082P04AtanP3 : Rat := ((1512783151429762679344621037770848087499524745014186602120063265625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G011082P04AtanP4 : Rat := ((17366097642931306346381085476104070633594616953356554491364278282880414563960019375390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G011082P04AtanP5 : Rat := ((199355305523328639858266436637000605682852168694868349252196485641826116290466168539707178766250652531728515625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G011082P04AtanP6 : Rat := ((2288512863249764281667012817397214733482792893575966130763835312118699996643444452052637874115091602720103764792899500252539306640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G011082P04AtanH6_exact : hsum (-q11EdgeS002G011082P04AtanDown ^ 2) 6 0 = q11EdgeS002G011082P04AtanH6 := by
  have hBridge1 : q11EdgeS002G011082P04AtanDown = N3.frac (107142747715) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (107142747715 : Int) * (107142747715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11479568387920137721225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082P04AtanDown * q11EdgeS002G011082P04AtanDown) = N3.frac (11479568387920137721225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P04AtanDown ^ 2) = (q11EdgeS002G011082P04AtanDown * q11EdgeS002G011082P04AtanDown) := pow_two q11EdgeS002G011082P04AtanDown
  have hBridge8 : (q11EdgeS002G011082P04AtanDown ^ 2) = N3.frac (11479568387920137721225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P04AtanDown ^ 2)) = N3.frac (-11479568387920137721225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11479568387920137721225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G011082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G011082P04AtanH5_exact : hsum (-q11EdgeS002G011082P04AtanDown ^ 2) 5 1 = q11EdgeS002G011082P04AtanH5 := by
  have hBridge1 : q11EdgeS002G011082P04AtanDown = N3.frac (107142747715) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (107142747715 : Int) * (107142747715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11479568387920137721225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082P04AtanDown * q11EdgeS002G011082P04AtanDown) = N3.frac (11479568387920137721225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P04AtanDown ^ 2) = (q11EdgeS002G011082P04AtanDown * q11EdgeS002G011082P04AtanDown) := pow_two q11EdgeS002G011082P04AtanDown
  have hBridge8 : (q11EdgeS002G011082P04AtanDown ^ 2) = N3.frac (11479568387920137721225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P04AtanDown ^ 2)) = N3.frac (-11479568387920137721225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11479568387920137721225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-11479568387920137721225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G011082P04AtanDown ^ 2)) * q11EdgeS002G011082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G011082P04AtanDown ^ 2)) * q11EdgeS002G011082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G011082P04AtanDown ^ 2)) * q11EdgeS002G011082P04AtanH6)) = q11EdgeS002G011082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082P04AtanDown ^ 2) 5 0 q11EdgeS002G011082P04AtanH6 q11EdgeS002G011082P04AtanH5 q11EdgeS002G011082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9b7242864621f6d0 : q11EdgeS002G011082P04AtanH4 = N3.frac (13194867900269639682276911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G011082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P04AtanH4_exact : hsum (-q11EdgeS002G011082P04AtanDown ^ 2) 4 2 = q11EdgeS002G011082P04AtanH4 := by
  have hBridge1 : q11EdgeS002G011082P04AtanDown = N3.frac (107142747715) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (107142747715 : Int) * (107142747715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11479568387920137721225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082P04AtanDown * q11EdgeS002G011082P04AtanDown) = N3.frac (11479568387920137721225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P04AtanDown ^ 2) = (q11EdgeS002G011082P04AtanDown * q11EdgeS002G011082P04AtanDown) := pow_two q11EdgeS002G011082P04AtanDown
  have hBridge8 : (q11EdgeS002G011082P04AtanDown ^ 2) = N3.frac (11479568387920137721225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P04AtanDown ^ 2)) = N3.frac (-11479568387920137721225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11479568387920137721225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P04AtanH4 = N3.frac (13194867900269639682276911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9b7242864621f6d0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11479568387920137721225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-11479568387920137721225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G011082P04AtanDown ^ 2)) * q11EdgeS002G011082P04AtanH5) = N3.frac (-11479568387920137721225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-11479568387920137721225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13194867900269639682276911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G011082P04AtanDown ^ 2)) * q11EdgeS002G011082P04AtanH5)) = N3.frac (13194867900269639682276911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13194867900269639682276911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13194867900269639682276911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G011082P04AtanDown ^ 2)) * q11EdgeS002G011082P04AtanH5)) = q11EdgeS002G011082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082P04AtanDown ^ 2) 4 1 q11EdgeS002G011082P04AtanH5 q11EdgeS002G011082P04AtanH4 q11EdgeS002G011082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9f12d34dbeefa311 : q11EdgeS002G011082P04AtanH3 = N3.frac (143628362376744366261085638129300616277588516802799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G011082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P04AtanH3_exact : hsum (-q11EdgeS002G011082P04AtanDown ^ 2) 3 3 = q11EdgeS002G011082P04AtanH3 := by
  have hBridge1 : q11EdgeS002G011082P04AtanDown = N3.frac (107142747715) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (107142747715 : Int) * (107142747715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11479568387920137721225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082P04AtanDown * q11EdgeS002G011082P04AtanDown) = N3.frac (11479568387920137721225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P04AtanDown ^ 2) = (q11EdgeS002G011082P04AtanDown * q11EdgeS002G011082P04AtanDown) := pow_two q11EdgeS002G011082P04AtanDown
  have hBridge8 : (q11EdgeS002G011082P04AtanDown ^ 2) = N3.frac (11479568387920137721225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P04AtanDown ^ 2)) = N3.frac (-11479568387920137721225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11479568387920137721225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P04AtanH3 = N3.frac (143628362376744366261085638129300616277588516802799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9f12d34dbeefa311
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082P04AtanH4 = N3.frac (13194867900269639682276911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9b7242864621f6d0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-11479568387920137721225 : Int) * (13194867900269639682276911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-151471388430717520154165758515914666906972135975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082P04AtanDown ^ 2)) * q11EdgeS002G011082P04AtanH4) = N3.frac (-151471388430717520154165758515914666906972135975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-151471388430717520154165758515914666906972135975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143628362376744366261085638129300616277588516802799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G011082P04AtanDown ^ 2)) * q11EdgeS002G011082P04AtanH4)) = N3.frac (143628362376744366261085638129300616277588516802799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143628362376744366261085638129300616277588516802799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143628362376744366261085638129300616277588516802799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G011082P04AtanDown ^ 2)) * q11EdgeS002G011082P04AtanH4)) = q11EdgeS002G011082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082P04AtanDown ^ 2) 3 2 q11EdgeS002G011082P04AtanH4 q11EdgeS002G011082P04AtanH3 q11EdgeS002G011082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f1baff7e64d79e3a : q11EdgeS002G011082P04AtanH2 = N3.frac (1216181057849676276976366547185469165040932878559562547211251257022976960893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G011082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P04AtanH2_exact : hsum (-q11EdgeS002G011082P04AtanDown ^ 2) 2 4 = q11EdgeS002G011082P04AtanH2 := by
  have hBridge1 : q11EdgeS002G011082P04AtanDown = N3.frac (107142747715) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (107142747715 : Int) * (107142747715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11479568387920137721225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082P04AtanDown * q11EdgeS002G011082P04AtanDown) = N3.frac (11479568387920137721225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P04AtanDown ^ 2) = (q11EdgeS002G011082P04AtanDown * q11EdgeS002G011082P04AtanDown) := pow_two q11EdgeS002G011082P04AtanDown
  have hBridge8 : (q11EdgeS002G011082P04AtanDown ^ 2) = N3.frac (11479568387920137721225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P04AtanDown ^ 2)) = N3.frac (-11479568387920137721225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11479568387920137721225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P04AtanH2 = N3.frac (1216181057849676276976366547185469165040932878559562547211251257022976960893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f1baff7e64d79e3a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082P04AtanH3 = N3.frac (143628362376744366261085638129300616277588516802799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9f12d34dbeefa311
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-11479568387920137721225 : Int) * (143628362376744366261085638129300616277588516802799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1648791608348812684971724165874673285502692395048278153404368094561708775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082P04AtanDown ^ 2)) * q11EdgeS002G011082P04AtanH3) = N3.frac (-1648791608348812684971724165874673285502692395048278153404368094561708775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1648791608348812684971724165874673285502692395048278153404368094561708775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1216181057849676276976366547185469165040932878559562547211251257022976960893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G011082P04AtanDown ^ 2)) * q11EdgeS002G011082P04AtanH3)) = N3.frac (1216181057849676276976366547185469165040932878559562547211251257022976960893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1216181057849676276976366547185469165040932878559562547211251257022976960893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1216181057849676276976366547185469165040932878559562547211251257022976960893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G011082P04AtanDown ^ 2)) * q11EdgeS002G011082P04AtanH3)) = q11EdgeS002G011082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082P04AtanDown ^ 2) 2 3 q11EdgeS002G011082P04AtanH3 q11EdgeS002G011082P04AtanH2 q11EdgeS002G011082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_623ab64be402e3ad : q11EdgeS002G011082P04AtanH1 = N3.frac (490620758572594545822344301247307412173089797130655883512518321310240997602685035677733689890138271) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G011082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P04AtanH1_exact : hsum (-q11EdgeS002G011082P04AtanDown ^ 2) 1 5 = q11EdgeS002G011082P04AtanH1 := by
  have hBridge1 : q11EdgeS002G011082P04AtanDown = N3.frac (107142747715) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (107142747715 : Int) * (107142747715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11479568387920137721225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082P04AtanDown * q11EdgeS002G011082P04AtanDown) = N3.frac (11479568387920137721225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P04AtanDown ^ 2) = (q11EdgeS002G011082P04AtanDown * q11EdgeS002G011082P04AtanDown) := pow_two q11EdgeS002G011082P04AtanDown
  have hBridge8 : (q11EdgeS002G011082P04AtanDown ^ 2) = N3.frac (11479568387920137721225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P04AtanDown ^ 2)) = N3.frac (-11479568387920137721225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11479568387920137721225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P04AtanH1 = N3.frac (490620758572594545822344301247307412173089797130655883512518321310240997602685035677733689890138271) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_623ab64be402e3ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082P04AtanH2 = N3.frac (1216181057849676276976366547185469165040932878559562547211251257022976960893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f1baff7e64d79e3a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-11479568387920137721225 : Int) * (1216181057849676276976366547185469165040932878559562547211251257022976960893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-2792246725135683210905712877859126300134947533730906345248290096691759052642931377570552192210785 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082P04AtanDown ^ 2)) * q11EdgeS002G011082P04AtanH2) = N3.frac (-2792246725135683210905712877859126300134947533730906345248290096691759052642931377570552192210785) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-2792246725135683210905712877859126300134947533730906345248290096691759052642931377570552192210785 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (490620758572594545822344301247307412173089797130655883512518321310240997602685035677733689890138271 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G011082P04AtanDown ^ 2)) * q11EdgeS002G011082P04AtanH2)) = N3.frac (490620758572594545822344301247307412173089797130655883512518321310240997602685035677733689890138271) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (490620758572594545822344301247307412173089797130655883512518321310240997602685035677733689890138271 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (490620758572594545822344301247307412173089797130655883512518321310240997602685035677733689890138271 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G011082P04AtanDown ^ 2)) * q11EdgeS002G011082P04AtanH2)) = q11EdgeS002G011082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082P04AtanDown ^ 2) 1 4 q11EdgeS002G011082P04AtanH2 q11EdgeS002G011082P04AtanH1 q11EdgeS002G011082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c942c2e49a0d65ed : q11EdgeS002G011082P04AtanH0 = N3.frac (1783867050963660298371982511610130198343796071455994575131501974994352603425308354448670445740197906685362536650835911407593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G011082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P04AtanH0_exact : hsum (-q11EdgeS002G011082P04AtanDown ^ 2) 0 6 = q11EdgeS002G011082P04AtanH0 := by
  have hBridge1 : q11EdgeS002G011082P04AtanDown = N3.frac (107142747715) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (107142747715 : Int) * (107142747715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11479568387920137721225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082P04AtanDown * q11EdgeS002G011082P04AtanDown) = N3.frac (11479568387920137721225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P04AtanDown ^ 2) = (q11EdgeS002G011082P04AtanDown * q11EdgeS002G011082P04AtanDown) := pow_two q11EdgeS002G011082P04AtanDown
  have hBridge8 : (q11EdgeS002G011082P04AtanDown ^ 2) = N3.frac (11479568387920137721225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P04AtanDown ^ 2)) = N3.frac (-11479568387920137721225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11479568387920137721225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P04AtanH0 = N3.frac (1783867050963660298371982511610130198343796071455994575131501974994352603425308354448670445740197906685362536650835911407593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c942c2e49a0d65ed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082P04AtanH1 = N3.frac (490620758572594545822344301247307412173089797130655883512518321310240997602685035677733689890138271) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_623ab64be402e3ad
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-11479568387920137721225 : Int) * (490620758572594545822344301247307412173089797130655883512518321310240997602685035677733689890138271 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-5632114550567354259569474587957030566690042974657319260144959088316198632362593429673784082937610499718361526278101501975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082P04AtanDown ^ 2)) * q11EdgeS002G011082P04AtanH1) = N3.frac (-5632114550567354259569474587957030566690042974657319260144959088316198632362593429673784082937610499718361526278101501975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-5632114550567354259569474587957030566690042974657319260144959088316198632362593429673784082937610499718361526278101501975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1783867050963660298371982511610130198343796071455994575131501974994352603425308354448670445740197906685362536650835911407593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G011082P04AtanDown ^ 2)) * q11EdgeS002G011082P04AtanH1)) = N3.frac (1783867050963660298371982511610130198343796071455994575131501974994352603425308354448670445740197906685362536650835911407593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1783867050963660298371982511610130198343796071455994575131501974994352603425308354448670445740197906685362536650835911407593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1783867050963660298371982511610130198343796071455994575131501974994352603425308354448670445740197906685362536650835911407593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G011082P04AtanDown ^ 2)) * q11EdgeS002G011082P04AtanH1)) = q11EdgeS002G011082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082P04AtanDown ^ 2) 0 5 q11EdgeS002G011082P04AtanH1 q11EdgeS002G011082P04AtanH0 q11EdgeS002G011082P04AtanH1_exact hBridge33
theorem q11EdgeS002G011082P04AtanP0_exact : (q11EdgeS002G011082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G011082P04AtanP0 := by
  have hBridge1 : q11EdgeS002G011082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G011082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6fa627ed0194083b : q11EdgeS002G011082P04AtanP1 = N3.frac (11479568387920137721225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G011082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P04AtanP1_exact : (q11EdgeS002G011082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G011082P04AtanP1 := by
  have hBridge1 : q11EdgeS002G011082P04AtanP1 = N3.frac (11479568387920137721225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6fa627ed0194083b
  have hBridge2 : q11EdgeS002G011082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G011082P04AtanDown = N3.frac (107142747715) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (107142747715 : Int) * (107142747715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11479568387920137721225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G011082P04AtanDown * q11EdgeS002G011082P04AtanDown) = N3.frac (11479568387920137721225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P04AtanDown ^ 2) = (q11EdgeS002G011082P04AtanDown * q11EdgeS002G011082P04AtanDown) := pow_two q11EdgeS002G011082P04AtanDown
  have hBridge10 : (q11EdgeS002G011082P04AtanDown ^ 2) = N3.frac (11479568387920137721225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11479568387920137721225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11479568387920137721225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P04AtanP0 * (q11EdgeS002G011082P04AtanDown ^ 2)) = N3.frac (11479568387920137721225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11479568387920137721225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (11479568387920137721225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082P04AtanP0 * (q11EdgeS002G011082P04AtanDown ^ 2)) = q11EdgeS002G011082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P04AtanDown ^ 2) 0 q11EdgeS002G011082P04AtanP0 q11EdgeS002G011082P04AtanP1 q11EdgeS002G011082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d5c82a7562d49281 : q11EdgeS002G011082P04AtanP2 = N3.frac (131780490372935349562368111254171135815500625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G011082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P04AtanP2_exact : (q11EdgeS002G011082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G011082P04AtanP2 := by
  have hBridge1 : q11EdgeS002G011082P04AtanP2 = N3.frac (131780490372935349562368111254171135815500625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d5c82a7562d49281
  have hBridge2 : q11EdgeS002G011082P04AtanP1 = N3.frac (11479568387920137721225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6fa627ed0194083b
  have hBridge3 : q11EdgeS002G011082P04AtanDown = N3.frac (107142747715) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (107142747715 : Int) * (107142747715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11479568387920137721225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G011082P04AtanDown * q11EdgeS002G011082P04AtanDown) = N3.frac (11479568387920137721225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P04AtanDown ^ 2) = (q11EdgeS002G011082P04AtanDown * q11EdgeS002G011082P04AtanDown) := pow_two q11EdgeS002G011082P04AtanDown
  have hBridge10 : (q11EdgeS002G011082P04AtanDown ^ 2) = N3.frac (11479568387920137721225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11479568387920137721225 : Int) * (11479568387920137721225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (131780490372935349562368111254171135815500625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P04AtanP1 * (q11EdgeS002G011082P04AtanDown ^ 2)) = N3.frac (131780490372935349562368111254171135815500625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (131780490372935349562368111254171135815500625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (131780490372935349562368111254171135815500625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082P04AtanP1 * (q11EdgeS002G011082P04AtanDown ^ 2)) = q11EdgeS002G011082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P04AtanDown ^ 2) 1 q11EdgeS002G011082P04AtanP1 q11EdgeS002G011082P04AtanP2 q11EdgeS002G011082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2ace983fa29e70ff : q11EdgeS002G011082P04AtanP3 = N3.frac (1512783151429762679344621037770848087499524745014186602120063265625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G011082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P04AtanP3_exact : (q11EdgeS002G011082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G011082P04AtanP3 := by
  have hBridge1 : q11EdgeS002G011082P04AtanP3 = N3.frac (1512783151429762679344621037770848087499524745014186602120063265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2ace983fa29e70ff
  have hBridge2 : q11EdgeS002G011082P04AtanP2 = N3.frac (131780490372935349562368111254171135815500625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d5c82a7562d49281
  have hBridge3 : q11EdgeS002G011082P04AtanDown = N3.frac (107142747715) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (107142747715 : Int) * (107142747715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11479568387920137721225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G011082P04AtanDown * q11EdgeS002G011082P04AtanDown) = N3.frac (11479568387920137721225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P04AtanDown ^ 2) = (q11EdgeS002G011082P04AtanDown * q11EdgeS002G011082P04AtanDown) := pow_two q11EdgeS002G011082P04AtanDown
  have hBridge10 : (q11EdgeS002G011082P04AtanDown ^ 2) = N3.frac (11479568387920137721225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (131780490372935349562368111254171135815500625 : Int) * (11479568387920137721225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1512783151429762679344621037770848087499524745014186602120063265625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P04AtanP2 * (q11EdgeS002G011082P04AtanDown ^ 2)) = N3.frac (1512783151429762679344621037770848087499524745014186602120063265625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1512783151429762679344621037770848087499524745014186602120063265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1512783151429762679344621037770848087499524745014186602120063265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082P04AtanP2 * (q11EdgeS002G011082P04AtanDown ^ 2)) = q11EdgeS002G011082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P04AtanDown ^ 2) 2 q11EdgeS002G011082P04AtanP2 q11EdgeS002G011082P04AtanP3 q11EdgeS002G011082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e85a578f0798c8f0 : q11EdgeS002G011082P04AtanP4 = N3.frac (17366097642931306346381085476104070633594616953356554491364278282880414563960019375390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G011082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P04AtanP4_exact : (q11EdgeS002G011082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G011082P04AtanP4 := by
  have hBridge1 : q11EdgeS002G011082P04AtanP4 = N3.frac (17366097642931306346381085476104070633594616953356554491364278282880414563960019375390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e85a578f0798c8f0
  have hBridge2 : q11EdgeS002G011082P04AtanP3 = N3.frac (1512783151429762679344621037770848087499524745014186602120063265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2ace983fa29e70ff
  have hBridge3 : q11EdgeS002G011082P04AtanDown = N3.frac (107142747715) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (107142747715 : Int) * (107142747715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11479568387920137721225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G011082P04AtanDown * q11EdgeS002G011082P04AtanDown) = N3.frac (11479568387920137721225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P04AtanDown ^ 2) = (q11EdgeS002G011082P04AtanDown * q11EdgeS002G011082P04AtanDown) := pow_two q11EdgeS002G011082P04AtanDown
  have hBridge10 : (q11EdgeS002G011082P04AtanDown ^ 2) = N3.frac (11479568387920137721225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1512783151429762679344621037770848087499524745014186602120063265625 : Int) * (11479568387920137721225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (17366097642931306346381085476104070633594616953356554491364278282880414563960019375390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P04AtanP3 * (q11EdgeS002G011082P04AtanDown ^ 2)) = N3.frac (17366097642931306346381085476104070633594616953356554491364278282880414563960019375390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17366097642931306346381085476104070633594616953356554491364278282880414563960019375390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (17366097642931306346381085476104070633594616953356554491364278282880414563960019375390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082P04AtanP3 * (q11EdgeS002G011082P04AtanDown ^ 2)) = q11EdgeS002G011082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P04AtanDown ^ 2) 3 q11EdgeS002G011082P04AtanP3 q11EdgeS002G011082P04AtanP4 q11EdgeS002G011082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c90c52274bf3348c : q11EdgeS002G011082P04AtanP5 = N3.frac (199355305523328639858266436637000605682852168694868349252196485641826116290466168539707178766250652531728515625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G011082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P04AtanP5_exact : (q11EdgeS002G011082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G011082P04AtanP5 := by
  have hBridge1 : q11EdgeS002G011082P04AtanP5 = N3.frac (199355305523328639858266436637000605682852168694868349252196485641826116290466168539707178766250652531728515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c90c52274bf3348c
  have hBridge2 : q11EdgeS002G011082P04AtanP4 = N3.frac (17366097642931306346381085476104070633594616953356554491364278282880414563960019375390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e85a578f0798c8f0
  have hBridge3 : q11EdgeS002G011082P04AtanDown = N3.frac (107142747715) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (107142747715 : Int) * (107142747715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11479568387920137721225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G011082P04AtanDown * q11EdgeS002G011082P04AtanDown) = N3.frac (11479568387920137721225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P04AtanDown ^ 2) = (q11EdgeS002G011082P04AtanDown * q11EdgeS002G011082P04AtanDown) := pow_two q11EdgeS002G011082P04AtanDown
  have hBridge10 : (q11EdgeS002G011082P04AtanDown ^ 2) = N3.frac (11479568387920137721225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17366097642931306346381085476104070633594616953356554491364278282880414563960019375390625 : Int) * (11479568387920137721225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (199355305523328639858266436637000605682852168694868349252196485641826116290466168539707178766250652531728515625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P04AtanP4 * (q11EdgeS002G011082P04AtanDown ^ 2)) = N3.frac (199355305523328639858266436637000605682852168694868349252196485641826116290466168539707178766250652531728515625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (199355305523328639858266436637000605682852168694868349252196485641826116290466168539707178766250652531728515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (199355305523328639858266436637000605682852168694868349252196485641826116290466168539707178766250652531728515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082P04AtanP4 * (q11EdgeS002G011082P04AtanDown ^ 2)) = q11EdgeS002G011082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P04AtanDown ^ 2) 4 q11EdgeS002G011082P04AtanP4 q11EdgeS002G011082P04AtanP5 q11EdgeS002G011082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bd6c25a9a596a79c : q11EdgeS002G011082P04AtanP6 = N3.frac (2288512863249764281667012817397214733482792893575966130763835312118699996643444452052637874115091602720103764792899500252539306640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G011082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P04AtanP6_exact : (q11EdgeS002G011082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G011082P04AtanP6 := by
  have hBridge1 : q11EdgeS002G011082P04AtanP6 = N3.frac (2288512863249764281667012817397214733482792893575966130763835312118699996643444452052637874115091602720103764792899500252539306640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bd6c25a9a596a79c
  have hBridge2 : q11EdgeS002G011082P04AtanP5 = N3.frac (199355305523328639858266436637000605682852168694868349252196485641826116290466168539707178766250652531728515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c90c52274bf3348c
  have hBridge3 : q11EdgeS002G011082P04AtanDown = N3.frac (107142747715) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (107142747715 : Int) * (107142747715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11479568387920137721225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G011082P04AtanDown * q11EdgeS002G011082P04AtanDown) = N3.frac (11479568387920137721225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P04AtanDown ^ 2) = (q11EdgeS002G011082P04AtanDown * q11EdgeS002G011082P04AtanDown) := pow_two q11EdgeS002G011082P04AtanDown
  have hBridge10 : (q11EdgeS002G011082P04AtanDown ^ 2) = N3.frac (11479568387920137721225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (199355305523328639858266436637000605682852168694868349252196485641826116290466168539707178766250652531728515625 : Int) * (11479568387920137721225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2288512863249764281667012817397214733482792893575966130763835312118699996643444452052637874115091602720103764792899500252539306640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P04AtanP5 * (q11EdgeS002G011082P04AtanDown ^ 2)) = N3.frac (2288512863249764281667012817397214733482792893575966130763835312118699996643444452052637874115091602720103764792899500252539306640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2288512863249764281667012817397214733482792893575966130763835312118699996643444452052637874115091602720103764792899500252539306640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2288512863249764281667012817397214733482792893575966130763835312118699996643444452052637874115091602720103764792899500252539306640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082P04AtanP5 * (q11EdgeS002G011082P04AtanDown ^ 2)) = q11EdgeS002G011082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P04AtanDown ^ 2) 5 q11EdgeS002G011082P04AtanP5 q11EdgeS002G011082P04AtanP6 q11EdgeS002G011082P04AtanP5_exact hBridge19
def q11EdgeS002G011082P04AtanSeries : QI := ⟨((3003781022516509306128040831623212288706113556869454727612487693622711235855838217299484446048710092292894022887167927727439453325355710770787957636546320439185 : Rat) / (9009 * 2 ^ 520)), ((3003781022544972982630938292315926017747470028859554502069170365073304819534732900322553272443582490555787164178558404698317946270925967236921917065713950353519 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS002G011082P04AtanShifted : QI := ⟨((3003781022516509306128040831623212288706113556869454727612487693622711235855838217299484446048710092292894022887167927727439453325355710770787957636546320439185 : Rat) / (9009 * 2 ^ 520)), ((3003781022544972982630938292315926017747470028859554502069170365073304819534732900322553272443582490555787164178558404698317946270925967236921917065713950353519 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS002G011082P04AtanPositive : QI := ⟨((4345811714361135013108800202517437943172359834265080751672583400428087958392908338532341948317254225577278148156785126490619952525032245265033395056417688082397335661517093057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4345811714363849520846676128153062388739208239410478934846014179694261433635712053883692277024276521214105949937313012612880489588524532337336693949763639928005350583867655999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G011082P04AtanValue : QI := ⟨((1620303290259 : Rat) / 1099511627776), ((1620303290261 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_064e8ab9d594273e : q11EdgeS002G011082P04AtanSeries.lo = N3.frac (3003781022516509306128040831623212288706113556869454727612487693622711235855838217299484446048710092292894022887167927727439453325355710770787957636546320439185) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G011082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8cf40f4314d5e07e : q11EdgeS002G011082P04AtanSeries.hi = N3.frac (3003781022544972982630938292315926017747470028859554502069170365073304819534732900322553272443582490555787164178558404698317946270925967236921917065713950353519) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G011082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P04AtanSeries_exact : atser q11EdgeS002G011082P04AtanRatio = q11EdgeS002G011082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G011082P04AtanRatio q11EdgeS002G011082P04AtanDown q11EdgeS002G011082P04AtanUp q11EdgeS002G011082P04AtanH0 q11EdgeS002G011082P04AtanP6 q11EdgeS002G011082P04AtanSeries
    q11EdgeS002G011082P04AtanDown_exact q11EdgeS002G011082P04AtanUp_exact q11EdgeS002G011082P04AtanH0_exact q11EdgeS002G011082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P04AtanDown = N3.frac (107142747715) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G011082P04AtanUp = N3.frac (26785686929) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G011082P04AtanH0 = N3.frac (1783867050963660298371982511610130198343796071455994575131501974994352603425308354448670445740197906685362536650835911407593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c942c2e49a0d65ed
  have hBridge7 : q11EdgeS002G011082P04AtanP6 = N3.frac (2288512863249764281667012817397214733482792893575966130763835312118699996643444452052637874115091602720103764792899500252539306640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bd6c25a9a596a79c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (107142747715 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 107142747715 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G011082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (107142747715 : Int) * (1783867050963660298371982511610130198343796071455994575131501974994352603425308354448670445740197906685362536650835911407593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (191128417398500502981430947465836238279452253319417739487723129055844159538551257866775695485118620750160910147692953099805827334399995 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G011082P04AtanDown * q11EdgeS002G011082P04AtanH0) = N3.frac (191128417398500502981430947465836238279452253319417739487723129055844159538551257866775695485118620750160910147692953099805827334399995) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (107142747715 : Int) * (2288512863249764281667012817397214733482792893575966130763835312118699996643444452052637874115091602720103764792899500252539306640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (245197556349701789463866953932061141133227842290004583335814307092142155874139915734892193646567188464355085429827330378907397719517508544921875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G011082P04AtanDown * q11EdgeS002G011082P04AtanP6) = N3.frac (245197556349701789463866953932061141133227842290004583335814307092142155874139915734892193646567188464355085429827330378907397719517508544921875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (245197556349701789463866953932061141133227842290004583335814307092142155874139915734892193646567188464355085429827330378907397719517508544921875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (245197556349701789463866953932061141133227842290004583335814307092142155874139915734892193646567188464355085429827330378907397719517508544921875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G011082P04AtanDown * q11EdgeS002G011082P04AtanP6) / (13 : Rat)) = N3.frac (245197556349701789463866953932061141133227842290004583335814307092142155874139915734892193646567188464355085429827330378907397719517508544921875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((191128417398500502981430947465836238279452253319417739487723129055844159538551257866775695485118620750160910147692953099805827334399995 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (245197556349701789463866953932061141133227842290004583335814307092142155874139915734892193646567188464355085429827330378907397719517508544921875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3003781022516509306128040831623212288706113556869454727612487693622711235855838217299484446048710092292894022887167927727439453325355710770787957636546320439185 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G011082P04AtanDown * q11EdgeS002G011082P04AtanH0) - ((q11EdgeS002G011082P04AtanDown * q11EdgeS002G011082P04AtanP6) / (13 : Rat))) = N3.frac (3003781022516509306128040831623212288706113556869454727612487693622711235855838217299484446048710092292894022887167927727439453325355710770787957636546320439185) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((191128417398500502981430947465836238279452253319417739487723129055844159538551257866775695485118620750160910147692953099805827334399995 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (245197556349701789463866953932061141133227842290004583335814307092142155874139915734892193646567188464355085429827330378907397719517508544921875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3003781022516849149941141518303409208304263393611065381401901639975214674485467926327526003971918652873288165010379523875845194005260876424027208903389582157935 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G011082P04AtanDown * q11EdgeS002G011082P04AtanH0) + ((q11EdgeS002G011082P04AtanDown * q11EdgeS002G011082P04AtanP6) / (13 : Rat))) = N3.frac (3003781022516849149941141518303409208304263393611065381401901639975214674485467926327526003971918652873288165010379523875845194005260876424027208903389582157935) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((26785686929 : Int) * 1099511627776 - (107142747715 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G011082P04AtanUp - q11EdgeS002G011082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((3003781022516849149941141518303409208304263393611065381401901639975214674485467926327526003971918652873288165010379523875845194005260876424027208903389582157935 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3003781022544972982630938292315926017747470028859554502069170365073304819534732900322553272443582490555787164178558404698317946270925967236921917065713950353519 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G011082P04AtanDown * q11EdgeS002G011082P04AtanH0) + ((q11EdgeS002G011082P04AtanDown * q11EdgeS002G011082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G011082P04AtanUp - q11EdgeS002G011082P04AtanDown)) = N3.frac (3003781022544972982630938292315926017747470028859554502069170365073304819534732900322553272443582490555787164178558404698317946270925967236921917065713950353519) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G011082P04AtanSeries.lo = N3.frac (3003781022516509306128040831623212288706113556869454727612487693622711235855838217299484446048710092292894022887167927727439453325355710770787957636546320439185) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_064e8ab9d594273e
  have hBridge52 : q11EdgeS002G011082P04AtanSeries.hi = N3.frac (3003781022544972982630938292315926017747470028859554502069170365073304819534732900322553272443582490555787164178558404698317946270925967236921917065713950353519) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8cf40f4314d5e07e
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (3003781022516509306128040831623212288706113556869454727612487693622711235855838217299484446048710092292894022887167927727439453325355710770787957636546320439185 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3003781022516509306128040831623212288706113556869454727612487693622711235855838217299484446048710092292894022887167927727439453325355710770787957636546320439185 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G011082P04AtanDown * q11EdgeS002G011082P04AtanH0) - ((q11EdgeS002G011082P04AtanDown * q11EdgeS002G011082P04AtanP6) / (13 : Rat))) = q11EdgeS002G011082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (3003781022544972982630938292315926017747470028859554502069170365073304819534732900322553272443582490555787164178558404698317946270925967236921917065713950353519 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3003781022544972982630938292315926017747470028859554502069170365073304819534732900322553272443582490555787164178558404698317946270925967236921917065713950353519 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G011082P04AtanDown * q11EdgeS002G011082P04AtanH0) + ((q11EdgeS002G011082P04AtanDown * q11EdgeS002G011082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G011082P04AtanUp - q11EdgeS002G011082P04AtanDown)) = q11EdgeS002G011082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_96f01e5f3579187a : q11EdgeS002G011082P04AtanShifted.lo = N3.frac (3003781022516509306128040831623212288706113556869454727612487693622711235855838217299484446048710092292894022887167927727439453325355710770787957636546320439185) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G011082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_72c51aadda3e5b33 : q11EdgeS002G011082P04AtanShifted.hi = N3.frac (3003781022544972982630938292315926017747470028859554502069170365073304819534732900322553272443582490555787164178558404698317946270925967236921917065713950353519) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G011082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P04AtanShifted_exact : atanS q11EdgeS002G011082P04AtanReduced = q11EdgeS002G011082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G011082P04AtanReduced q11EdgeS002G011082P04AtanRatio q11EdgeS002G011082P04AtanIndex q11EdgeS002G011082P04AtanSeries q11EdgeS002G011082P04AtanShifted
    q11EdgeS002G011082P04AtanIndex_exact q11EdgeS002G011082P04AtanRatio_exact q11EdgeS002G011082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P04AtanSeries.lo = N3.frac (3003781022516509306128040831623212288706113556869454727612487693622711235855838217299484446048710092292894022887167927727439453325355710770787957636546320439185) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_064e8ab9d594273e
  have hBridge5 : q11EdgeS002G011082P04AtanSeries.hi = N3.frac (3003781022544972982630938292315926017747470028859554502069170365073304819534732900322553272443582490555787164178558404698317946270925967236921917065713950353519) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8cf40f4314d5e07e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (3003781022516509306128040831623212288706113556869454727612487693622711235855838217299484446048710092292894022887167927727439453325355710770787957636546320439185 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3003781022516509306128040831623212288706113556869454727612487693622711235855838217299484446048710092292894022887167927727439453325355710770787957636546320439185 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G011082P04AtanSeries.lo) = N3.frac (3003781022516509306128040831623212288706113556869454727612487693622711235855838217299484446048710092292894022887167927727439453325355710770787957636546320439185) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (3003781022544972982630938292315926017747470028859554502069170365073304819534732900322553272443582490555787164178558404698317946270925967236921917065713950353519 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3003781022544972982630938292315926017747470028859554502069170365073304819534732900322553272443582490555787164178558404698317946270925967236921917065713950353519 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G011082P04AtanSeries.hi) = N3.frac (3003781022544972982630938292315926017747470028859554502069170365073304819534732900322553272443582490555787164178558404698317946270925967236921917065713950353519) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G011082P04AtanShifted.lo = N3.frac (3003781022516509306128040831623212288706113556869454727612487693622711235855838217299484446048710092292894022887167927727439453325355710770787957636546320439185) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_96f01e5f3579187a
  have hBridge17 : q11EdgeS002G011082P04AtanShifted.hi = N3.frac (3003781022544972982630938292315926017747470028859554502069170365073304819534732900322553272443582490555787164178558404698317946270925967236921917065713950353519) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_72c51aadda3e5b33
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (3003781022516509306128040831623212288706113556869454727612487693622711235855838217299484446048710092292894022887167927727439453325355710770787957636546320439185 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3003781022516509306128040831623212288706113556869454727612487693622711235855838217299484446048710092292894022887167927727439453325355710770787957636546320439185 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G011082P04AtanSeries.lo) = q11EdgeS002G011082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (3003781022544972982630938292315926017747470028859554502069170365073304819534732900322553272443582490555787164178558404698317946270925967236921917065713950353519 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3003781022544972982630938292315926017747470028859554502069170365073304819534732900322553272443582490555787164178558404698317946270925967236921917065713950353519 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G011082P04AtanSeries.hi) = q11EdgeS002G011082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G011082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_62f693fcb9dbfe0c : q11EdgeS002G011082P04AtanPositive.lo = N3.frac (4345811714361135013108800202517437943172359834265080751672583400428087958392908338532341948317254225577278148156785126490619952525032245265033395056417688082397335661517093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G011082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8d7ec57437f816fd : q11EdgeS002G011082P04AtanPositive.hi = N3.frac (4345811714363849520846676128153062388739208239410478934846014179694261433635712053883692277024276521214105949937313012612880489588524532337336693949763639928005350583867655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G011082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P04AtanPositive_exact : atanP q11EdgeS002G011082P04AtanMagnitude = q11EdgeS002G011082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G011082P04AtanMagnitude q11EdgeS002G011082P04AtanReduced q11EdgeS002G011082P04AtanShifted q11EdgeS002G011082P04AtanPositive
    q11EdgeS002G011082P04AtanReduced_exact q11EdgeS002G011082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P04AtanMagnitude = N3.frac (129058730882836543811) (12576226293750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12576226293750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12576226293749999999 rfl
  have hInt7 : (1 : Int) * 12576226293750000000 < (129058730882836543811 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116482504589086543810 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G011082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G011082P04AtanShifted.lo = N3.frac (3003781022516509306128040831623212288706113556869454727612487693622711235855838217299484446048710092292894022887167927727439453325355710770787957636546320439185) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_96f01e5f3579187a
  have hBridge24 : q11EdgeS002G011082P04AtanShifted.hi = N3.frac (3003781022544972982630938292315926017747470028859554502069170365073304819534732900322553272443582490555787164178558404698317946270925967236921917065713950353519) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_72c51aadda3e5b33
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (3003781022544972982630938292315926017747470028859554502069170365073304819534732900322553272443582490555787164178558404698317946270925967236921917065713950353519 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4345811714361135013108800202517437943172359834265080751672583400428087958392908338532341948317254225577278148156785126490619952525032245265033395056417688082397335661517093057 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G011082P04AtanShifted.hi) = N3.frac (4345811714361135013108800202517437943172359834265080751672583400428087958392908338532341948317254225577278148156785126490619952525032245265033395056417688082397335661517093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (3003781022516509306128040831623212288706113556869454727612487693622711235855838217299484446048710092292894022887167927727439453325355710770787957636546320439185 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4345811714363849520846676128153062388739208239410478934846014179694261433635712053883692277024276521214105949937313012612880489588524532337336693949763639928005350583867655999 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G011082P04AtanShifted.lo) = N3.frac (4345811714363849520846676128153062388739208239410478934846014179694261433635712053883692277024276521214105949937313012612880489588524532337336693949763639928005350583867655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G011082P04AtanPositive.lo = N3.frac (4345811714361135013108800202517437943172359834265080751672583400428087958392908338532341948317254225577278148156785126490619952525032245265033395056417688082397335661517093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_62f693fcb9dbfe0c
  have hBridge46 : q11EdgeS002G011082P04AtanPositive.hi = N3.frac (4345811714363849520846676128153062388739208239410478934846014179694261433635712053883692277024276521214105949937313012612880489588524532337336693949763639928005350583867655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8d7ec57437f816fd
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4345811714361135013108800202517437943172359834265080751672583400428087958392908338532341948317254225577278148156785126490619952525032245265033395056417688082397335661517093057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4345811714361135013108800202517437943172359834265080751672583400428087958392908338532341948317254225577278148156785126490619952525032245265033395056417688082397335661517093057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G011082P04AtanShifted.hi) = q11EdgeS002G011082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4345811714363849520846676128153062388739208239410478934846014179694261433635712053883692277024276521214105949937313012612880489588524532337336693949763639928005350583867655999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4345811714363849520846676128153062388739208239410478934846014179694261433635712053883692277024276521214105949937313012612880489588524532337336693949763639928005350583867655999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G011082P04AtanShifted.lo) = q11EdgeS002G011082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G011082P04AtanValue_exact : atanI q11EdgeS002G011082P04AtanArgument = q11EdgeS002G011082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G011082P04AtanArgument q11EdgeS002G011082P04AtanMagnitude q11EdgeS002G011082P04AtanPositive q11EdgeS002G011082P04AtanValue
    q11EdgeS002G011082P04AtanMagnitude_exact q11EdgeS002G011082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P04AtanArgument = N3.frac (129058730882836543811) (12576226293750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12576226293750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12576226293749999999 rfl
  have hInt7 : (0 : Int) * 12576226293750000000 ≤ (129058730882836543811 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129058730882836543811 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G011082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G011082P04AtanPositive.lo = N3.frac (4345811714361135013108800202517437943172359834265080751672583400428087958392908338532341948317254225577278148156785126490619952525032245265033395056417688082397335661517093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_62f693fcb9dbfe0c
  have hBridge10 : q11EdgeS002G011082P04AtanPositive.hi = N3.frac (4345811714363849520846676128153062388739208239410478934846014179694261433635712053883692277024276521214105949937313012612880489588524532337336693949763639928005350583867655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8d7ec57437f816fd
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1620303290259 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4345811714361135013108800202517437943172359834265080751672583400428087958392908338532341948317254225577278148156785126490619952525032245265033395056417688082397335661517093057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 847254077401288794609255527386508689640815255321164022151179343628078236213119847979436968714481181671255548125727088920864915877456671266811723972365400000112748749737951232 rfl
  have hInt13 : (4345811714361135013108800202517437943172359834265080751672583400428087958392908338532341948317254225577278148156785126490619952525032245265033395056417688082397335661517093057 : Int) * 1099511627776 < ((1620303290259 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2101743521252345416085627070485475386591157563959033046694317849889728700967851458514901057461925873505978265604791779051338910544731479334931946532903438399887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G011082P04AtanPositive.lo) = N3.frac (1620303290259) 1099511627776 := root129_rdn_cert (1620303290259 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1620303290261 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4345811714363849520846676128153062388739208239410478934846014179694261433635712053883692277024276521214105949937313012612880489588524532337336693949763639928005350583867655999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 882889300230161108262534528937521577055132772732856378716230689120221195055908217775844620110912995214108905242251876397044711544550092462534982331676485305878453218101428223 rfl
  have hInt17 : (4345811714363849520846676128153062388739208239410478934846014179694261433635712053883692277024276521214105949937313012612880489588524532337336693949763639928005350583867655999 : Int) * 1099511627776 ≤ (1620303290261 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2066108298423473102432348068934462499176840046547340690129266504397585742125063088718493406065494059963124908488266991575159114877638058139208688173592353094121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G011082P04AtanPositive.hi) = N3.frac (1620303290261) 1099511627776 := root129_rup_cert (1620303290261 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G011082P04AtanValue.lo = N3.frac (1620303290259) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G011082P04AtanValue.hi = N3.frac (1620303290261) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1620303290259 : Int) * 1099511627776 = (1620303290259 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G011082P04AtanPositive.lo) = q11EdgeS002G011082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1620303290261 : Int) * 1099511627776 = (1620303290261 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G011082P04AtanPositive.hi) = q11EdgeS002G011082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G011082P04 : EV := ⟨⟨((-80123496783 : Rat) / 137438953472), ((-160246993195 : Rat) / 274877906944)⟩, ⟨((551684006555 : Rat) / 1099511627776), ((551684007457 : Rat) / 1099511627776)⟩, ⟨((1620303290259 : Rat) / 1099511627776), ((1620303290261 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G011082P04AtU_exact : edge q11EdgeS002G011082P04U q11EdgeS002G011082Y = q11EdgeS002G011082P04 := by
  refine q11Edge082_exact q11EdgeS002G011082P04U q11EdgeS002G011082Y q11EdgeS002G011082P04LogArgument q11EdgeS002G011082P04AtanArgument q11EdgeS002G011082P04LogValue q11EdgeS002G011082P04AtanValue q11EdgeS002G011082P04
    q11EdgeS002G011082P04LogArgument_exact q11EdgeS002G011082P04AtanArgument_exact q11EdgeS002G011082P04LogValue_exact q11EdgeS002G011082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P04U = N3.frac (129058730882836543811) (78511046564278445000) := rfl
  have hBridge5 : q11EdgeS002G011082Y = N3.frac (2515245258750000) (15702209312855689) := rfl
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
  have hInt17 : 0 < (78511046564278445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78511046564278444999 rfl
  have hInt18 : (0 : Int) * 78511046564278445000 ≤ (129058730882836543811 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129058730882836543811 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G011082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15702209312855689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15702209312855688 rfl
  have hInt22 : (0 : Int) * 15702209312855689 ≤ (2515245258750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2515245258750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G011082P04LogValue.lo = N3.frac (551684006555) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G011082P04LogValue.hi = N3.frac (551684007457) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (551684006555 : Int) * (1099511627776 : Int) = (551684006555 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P04LogValue.lo) = N3.frac (551684006555) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (551684007457 : Int) * (1099511627776 : Int) = (551684007457 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P04LogValue.hi) = N3.frac (551684007457) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G011082P04AtanValue.lo = N3.frac (1620303290259) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G011082P04AtanValue.hi = N3.frac (1620303290261) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((551684006555 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-547827621221 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P04LogValue.lo) - (1 : Rat)) = N3.frac (-547827621221) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (86323808606287125276860088320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (129058730882836543811 : Int) * (-547827621221 : Int) * (86323808606287125276860088320000 : Int) = (-70701937537345553052949279813231 : Int) * 78511046564278445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G011082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P04LogValue.lo) - (1 : Rat))) = N3.frac (-70701937537345553052949279813231) (86323808606287125276860088320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1079047607578589065960751104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2515245258750000 : Int) * (1620303290259 : Int) * (1079047607578589065960751104 : Int) = (254716260535060925594765625 : Int) * 15702209312855689 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G011082Y * q11EdgeS002G011082P04AtanValue.lo) = N3.frac (254716260535060925594765625) (1079047607578589065960751104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (86323808606287125276860088320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1079047607578589065960751104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (86323808606287125276860088320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-70701937537345553052949279813231 : Int) * 1079047607578589065960751104 + (254716260535060925594765625 : Int) * 86323808606287125276860088320000) * (86323808606287125276860088320000 : Int) = (-50324636694540679005368029813231 : Int) * 86323808606287125276860088320000 * 1079047607578589065960751104 := rfl
  have hBridge57 : ((q11EdgeS002G011082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082P04AtanValue.lo)) = N3.frac (-50324636694540679005368029813231) (86323808606287125276860088320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((551684007457 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-547827620319 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P04LogValue.hi) - (1 : Rat)) = N3.frac (-547827620319) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (86323808606287125276860088320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (129058730882836543811 : Int) * (-547827620319 : Int) * (86323808606287125276860088320000 : Int) = (-70701937420934577796630717295709 : Int) * 78511046564278445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G011082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P04LogValue.hi) - (1 : Rat))) = N3.frac (-70701937420934577796630717295709) (86323808606287125276860088320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1079047607578589065960751104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2515245258750000 : Int) * (1620303290261 : Int) * (1079047607578589065960751104 : Int) = (254716260535375331252109375 : Int) * 15702209312855689 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G011082Y * q11EdgeS002G011082P04AtanValue.hi) = N3.frac (254716260535375331252109375) (1079047607578589065960751104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (86323808606287125276860088320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1079047607578589065960751104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (86323808606287125276860088320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-70701937420934577796630717295709 : Int) * 1079047607578589065960751104 + (254716260535375331252109375 : Int) * 86323808606287125276860088320000) * (86323808606287125276860088320000 : Int) = (-50324636578104551296461967295709 : Int) * 86323808606287125276860088320000 * 1079047607578589065960751104 := rfl
  have hBridge77 : ((q11EdgeS002G011082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082P04AtanValue.hi)) = N3.frac (-50324636578104551296461967295709) (86323808606287125276860088320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (86323808606287125276860088320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-640987974264 : Int) * 86323808606287125276860088320000 ≤ (-50324636694540679005368029813231 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46991499718027064893212924575744 rfl
  have hInt80 : (-50324636694540679005368029813231 : Int) * 1099511627776 < ((-640987974264 : Int)+1) * 86323808606287125276860088320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39332308888260060383647163744255 rfl
  have hBridge81 : (rdn ((q11EdgeS002G011082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082P04AtanValue.lo))) = N3.frac (-640987974264) 1099511627776 := root129_rdn_cert (-640987974264 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (86323808606287125276860088320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-640987972780 : Int)-1) * 86323808606287125276860088320000 < (-50324636578104551296461967295709 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51659645747742570225136687906815 rfl
  have hInt84 : (-50324636578104551296461967295709 : Int) * 1099511627776 ≤ (-640987972780 : Int) * 86323808606287125276860088320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34664162858544555051723400413184 rfl
  have hBridge85 : (rup ((q11EdgeS002G011082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082P04AtanValue.hi))) = N3.frac (-640987972780) 1099511627776 := root129_rup_cert (-640987972780 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G011082P04.g.lo = N3.frac (-80123496783) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-640987974264 : Int) * 137438953472 = (-80123496783 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G011082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082P04AtanValue.lo))) = q11EdgeS002G011082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G011082P04.g.hi = N3.frac (-160246993195) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-640987972780 : Int) * 274877906944 = (-160246993195 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G011082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082P04AtanValue.hi))) = q11EdgeS002G011082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G011082P04.l.lo = N3.frac (551684006555) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (551684006555 : Int) * 1099511627776 = (551684006555 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P04LogValue.lo) = q11EdgeS002G011082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G011082P04.l.hi = N3.frac (551684007457) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (551684007457 : Int) * 1099511627776 = (551684007457 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P04LogValue.hi) = q11EdgeS002G011082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G011082P04.a.lo = N3.frac (1620303290259) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1620303290259 : Int) * 1099511627776 = (1620303290259 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G011082P04AtanValue.lo = q11EdgeS002G011082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G011082P04.a.hi = N3.frac (1620303290261) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1620303290261 : Int) * 1099511627776 = (1620303290261 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G011082P04AtanValue.hi = q11EdgeS002G011082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G011082P04_exact : edge (q11EdgeS002G011082X - pinnedEdge 4) q11EdgeS002G011082Y = q11EdgeS002G011082P04 := by
  rw [q11EdgeS002G011082P04U_exact]
  exact q11EdgeS002G011082P04AtU_exact

end Li2Lean.P0.Q11Data
end
