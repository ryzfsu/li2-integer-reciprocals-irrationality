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
def q11EdgeS002G011082P00U : Rat := ((168314254164975766311 : Rat) / 78511046564278445000)
def q11EdgeS002G011082P00LogArgument : Rat := ((28487849622903670957934659957901682548721 : Rat) / 6163984432618298222817103491618025000000)
def q11EdgeS002G011082P00AtanArgument : Rat := ((56104751388325255437 : Rat) / 4192075431250000000)
theorem q11EdgeS002G011082P00U_exact : q11EdgeS002G011082X - pinnedEdge 0 = q11EdgeS002G011082P00U := by
  have hBridge1 : q11EdgeS002G011082X = N3.frac (187942015806045377561) (78511046564278445000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187942015806045377561 : Int) * 32 - (8 : Int) * 78511046564278445000) * (78511046564278445000 : Int) = (168314254164975766311 : Int) * 78511046564278445000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G011082X - pinnedEdge 0) = N3.frac (168314254164975766311) (78511046564278445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G011082P00U = N3.frac (168314254164975766311) (78511046564278445000) := rfl
  have hInt9 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (168314254164975766311 : Int) * 78511046564278445000 = (168314254164975766311 : Int) * 78511046564278445000 := rfl
  have hBridge12 : (q11EdgeS002G011082X - pinnedEdge 0) = q11EdgeS002G011082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G011082P00LogArgument_exact : q11EdgeS002G011082P00U ^ 2 + q11EdgeS002G011082Y ^ 2 = q11EdgeS002G011082P00LogArgument := by
  have hBridge1 : q11EdgeS002G011082P00U = N3.frac (168314254164975766311) (78511046564278445000) := rfl
  have hInt2 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (168314254164975766311 : Int) * (168314254164975766311 : Int) * (6163984432618298222817103491618025000000 : Int) = (28329688155112062096645597457901682548721 : Int) * 78511046564278445000 * 78511046564278445000 := rfl
  have hBridge6 : (q11EdgeS002G011082P00U * q11EdgeS002G011082P00U) = N3.frac (28329688155112062096645597457901682548721) (6163984432618298222817103491618025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P00U ^ 2) = (q11EdgeS002G011082P00U * q11EdgeS002G011082P00U) := pow_two q11EdgeS002G011082P00U
  have hBridge8 : (q11EdgeS002G011082P00U ^ 2) = N3.frac (28329688155112062096645597457901682548721) (6163984432618298222817103491618025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((28329688155112062096645597457901682548721 : Int) * 246559377304731928912684139664721 + (6326458711664354451562500000000 : Int) * 6163984432618298222817103491618025000000) * (6163984432618298222817103491618025000000 : Int) = (28487849622903670957934659957901682548721 : Int) * 6163984432618298222817103491618025000000 * 246559377304731928912684139664721 := rfl
  have hBridge21 : ((q11EdgeS002G011082P00U ^ 2) + (q11EdgeS002G011082Y ^ 2)) = N3.frac (28487849622903670957934659957901682548721) (6163984432618298222817103491618025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G011082P00LogArgument = N3.frac (28487849622903670957934659957901682548721) (6163984432618298222817103491618025000000) := rfl
  have hInt23 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28487849622903670957934659957901682548721 : Int) * 6163984432618298222817103491618025000000 = (28487849622903670957934659957901682548721 : Int) * 6163984432618298222817103491618025000000 := rfl
  have hBridge26 : ((q11EdgeS002G011082P00U ^ 2) + (q11EdgeS002G011082Y ^ 2)) = q11EdgeS002G011082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G011082P00AtanArgument_exact : q11EdgeS002G011082P00U / q11EdgeS002G011082Y = q11EdgeS002G011082P00AtanArgument := by
  have hBridge1 : q11EdgeS002G011082P00U = N3.frac (168314254164975766311) (78511046564278445000) := rfl
  have hBridge2 : q11EdgeS002G011082Y = N3.frac (2515245258750000) (15702209312855689) := rfl
  have hInt3 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4192075431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2515245258750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (168314254164975766311 : Int) * 15702209312855689 * (4192075431250000000 : Int) = (56104751388325255437 : Int) * 78511046564278445000 * (2515245258750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G011082P00U / q11EdgeS002G011082Y) = N3.frac (56104751388325255437) (4192075431250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G011082P00AtanArgument = N3.frac (56104751388325255437) (4192075431250000000) := rfl
  have hInt10 : (4192075431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4192075431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (56104751388325255437 : Int) * 4192075431250000000 = (56104751388325255437 : Int) * 4192075431250000000 := rfl
  have hBridge13 : (q11EdgeS002G011082P00U / q11EdgeS002G011082Y) = q11EdgeS002G011082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G011082P00LogK : Int := 2
def q11EdgeS002G011082P00LogDown : Rat := ((79399540217 : Rat) / 68719476736)
def q11EdgeS002G011082P00LogUp : Rat := ((1270392643473 : Rat) / 1099511627776)
def q11EdgeS002G011082P00LogY : Rat := ((10680063481 : Rat) / 148119016953)
theorem q11EdgeS002G011082P00LogK_exact : logRed q11EdgeS002G011082P00LogArgument = q11EdgeS002G011082P00LogK := by
  have hBridge1 : q11EdgeS002G011082P00LogArgument = N3.frac (28487849622903670957934659957901682548721) (6163984432618298222817103491618025000000) := rfl
  have hInt2 : (6163984432618298222817103491618025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1960060424533358710321611830413618601681 : Int) * 28487849622903670957934659957901682548721 + (-9058735828473301355015354416159893253367 : Int) * 6163984432618298222817103491618025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G011082P00LogArgument.num = (28487849622903670957934659957901682548721 : Int) ∧ q11EdgeS002G011082P00LogArgument.den = (6163984432618298222817103491618025000000 : Nat) := N3.canonical hInt2 (1960060424533358710321611830413618601681) (-9058735828473301355015354416159893253367) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 28487849622903670957934659957901682548721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (28487849622903670957934659957901682548721 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 28487849622903670957934659957901682548721 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6163984432618298222817103491618025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6163984432618298222817103491618025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6163984432618298222817103491618025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24655937730473192891268413966472100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28487849622903670957934659957901682548721 : Int) * 1 * (24655937730473192891268413966472100000000 : Int) = (28487849622903670957934659957901682548721 : Int) * 6163984432618298222817103491618025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G011082P00LogArgument / pow2z (2 : Int)) = N3.frac (28487849622903670957934659957901682548721) (24655937730473192891268413966472100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (24655937730473192891268413966472100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24655937730473192891268413966472099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (28487849622903670957934659957901682548721 : Int) * 3 ≤ (4 : Int) * 24655937730473192891268413966472100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13160202053181758691269675992183352353837 rfl
  have hBridge42 : (q11EdgeS002G011082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (24655937730473192891268413966472100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24655937730473192891268413966472099999999 rfl
  have hInt45 : (2 : Int) * 24655937730473192891268413966472100000000 ≤ (28487849622903670957934659957901682548721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36151673407764627091267151940760847646163 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G011082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G011082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G011082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 28487849622903670957934659957901682548721 : Int) - (Nat.log2 6163984432618298222817103491618025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G011082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G011082P00LogDown_exact : rdn (q11EdgeS002G011082P00LogArgument / pow2z q11EdgeS002G011082P00LogK) = q11EdgeS002G011082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G011082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G011082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G011082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P00LogArgument = N3.frac (28487849622903670957934659957901682548721) (6163984432618298222817103491618025000000) := rfl
  have hInt10 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24655937730473192891268413966472100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28487849622903670957934659957901682548721 : Int) * 1 * (24655937730473192891268413966472100000000 : Int) = (28487849622903670957934659957901682548721 : Int) * 6163984432618298222817103491618025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P00LogArgument / pow2z q11EdgeS002G011082P00LogK) = N3.frac (28487849622903670957934659957901682548721) (24655937730473192891268413966472100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24655937730473192891268413966472100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1270392643472 : Int) * 24655937730473192891268413966472100000000 ≤ (28487849622903670957934659957901682548721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19859260033996107398230715578307936874496 rfl
  have hInt18 : (28487849622903670957934659957901682548721 : Int) * 1099511627776 < ((1270392643472 : Int)+1) * 24655937730473192891268413966472100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4796677696477085493037698388164163125503 rfl
  have hBridge19 : (rdn (q11EdgeS002G011082P00LogArgument / pow2z q11EdgeS002G011082P00LogK)) = N3.frac (1270392643472) 1099511627776 := root129_rdn_cert (1270392643472 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G011082P00LogDown = N3.frac (79399540217) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1270392643472 : Int) * 68719476736 = (79399540217 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G011082P00LogArgument / pow2z q11EdgeS002G011082P00LogK)) = q11EdgeS002G011082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G011082P00LogUp_exact : rup (q11EdgeS002G011082P00LogArgument / pow2z q11EdgeS002G011082P00LogK) = q11EdgeS002G011082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G011082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G011082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G011082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P00LogArgument = N3.frac (28487849622903670957934659957901682548721) (6163984432618298222817103491618025000000) := rfl
  have hInt10 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24655937730473192891268413966472100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28487849622903670957934659957901682548721 : Int) * 1 * (24655937730473192891268413966472100000000 : Int) = (28487849622903670957934659957901682548721 : Int) * 6163984432618298222817103491618025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P00LogArgument / pow2z q11EdgeS002G011082P00LogK) = N3.frac (28487849622903670957934659957901682548721) (24655937730473192891268413966472100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24655937730473192891268413966472100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1270392643473 : Int)-1) * 24655937730473192891268413966472100000000 < (28487849622903670957934659957901682548721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19859260033996107398230715578307936874495 rfl
  have hInt18 : (28487849622903670957934659957901682548721 : Int) * 1099511627776 ≤ (1270392643473 : Int) * 24655937730473192891268413966472100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4796677696477085493037698388164163125504 rfl
  have hBridge19 : (rup (q11EdgeS002G011082P00LogArgument / pow2z q11EdgeS002G011082P00LogK)) = N3.frac (1270392643473) 1099511627776 := root129_rup_cert (1270392643473 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G011082P00LogUp = N3.frac (1270392643473) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1270392643473 : Int) * 1099511627776 = (1270392643473 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G011082P00LogArgument / pow2z q11EdgeS002G011082P00LogK)) = q11EdgeS002G011082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G011082P00LogY_exact : logCoordinate q11EdgeS002G011082P00LogDown = q11EdgeS002G011082P00LogY := by
  have hBridge1 : q11EdgeS002G011082P00LogDown = N3.frac (79399540217) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((79399540217 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (10680063481 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS002G011082P00LogDown - (1 : Rat)) = N3.frac (10680063481) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((79399540217 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (148119016953 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS002G011082P00LogDown + (1 : Rat)) = N3.frac (148119016953) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (148119016953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (148119016953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10680063481 : Int) * 68719476736 * (148119016953 : Int) = (10680063481 : Int) * 68719476736 * (148119016953 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G011082P00LogDown - (1 : Rat)) / (q11EdgeS002G011082P00LogDown + (1 : Rat))) = N3.frac (10680063481) (148119016953) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G011082P00LogDown = ((q11EdgeS002G011082P00LogDown - (1 : Rat)) / (q11EdgeS002G011082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G011082P00LogDown = N3.frac (10680063481) (148119016953) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G011082P00LogY = N3.frac (10680063481) (148119016953) := rfl
  have hInt23 : (148119016953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (148119016953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10680063481 : Int) * 148119016953 = (10680063481 : Int) * 148119016953 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G011082P00LogDown = q11EdgeS002G011082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G011082P00LogH0 : Rat := ((72603828094181884950706779958344209353647205977792548413479081191240961266826025046498629059176717718772123449764 : Rat) / 72477828939429530356931732852014799099617462930496645001551501749093914892397329047534719803009574953921428496995)
def q11EdgeS002G011082P00LogH1 : Rat := ((1104637960532701435521136235655590122462559457586027151669973586458417961717450212265101329 : Rat) / 3303570152100029996385918607611282036079436261045456036264753473408406246231431095271929555)
def q11EdgeS002G011082P00LogH2 : Rat := ((30227917744136629017816137550022550332692373655799170915954094396704 : Rat) / 150578127263811988781882214337004159915852496478959339983577196963395)
def q11EdgeS002G011082P00LogH3 : Rat := ((196893904520191483599364198677236160521174005 : Rat) / 1372682968204164353988633762637271908349055831)
def q11EdgeS002G011082P00LogH4 : Rat := ((2992077145900960789908 : Rat) / 26814630557150457271811)
def q11EdgeS002G011082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G011082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G011082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G011082P00LogP1 : Rat := ((114063755958189837361 : Rat) / 21939243183123101404209)
def q11EdgeS002G011082P00LogP2 : Rat := ((13010540423289487622597665531899631444321 : Rat) / 481330391448213474775235215470212227602915681)
def q11EdgeS002G011082P00LogP3 : Rat := ((1484031107726256022429982826520423930004510096364780517076881 : Rat) / 10560024509410191421067064382075616409683162090732213453393725501329)
def q11EdgeS002G011082P00LogP4 : Rat := ((169274162106049799760613994420065150201799671562572692760882151534513088523151041 : Rat) / 231678945731690415330960525728583415517259166359031981764021672161109009475970492395693761)
def q11EdgeS002G011082P00LogP5 : Rat := ((19308046716491530235509140175891018423519066083080222420812280527795065815340865038942846659027842801 : Rat) / 5082860730817135895161446200011427469323822075645219259849066356429962862583708790346590739431840321443840440049)
def q11EdgeS002G011082P00LogP6 : Rat := ((2202348328699218507391816298180007084326730868021660682982288502427511857809377024829796650759617571020028670860864688161 : Rat) / 111514117639343954000867734616715916864442218885924604742430734179805822671756946570014392945269734169201200262099546128470772380766241)
theorem q11EdgeS002G011082P00LogH6_exact : hsum (q11EdgeS002G011082P00LogY ^ 2) 6 0 = q11EdgeS002G011082P00LogH6 := by
  have hBridge1 : q11EdgeS002G011082P00LogY = N3.frac (10680063481) (148119016953) := rfl
  have hInt2 : (148119016953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (148119016953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (21939243183123101404209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10680063481 : Int) * (10680063481 : Int) * (21939243183123101404209 : Int) = (114063755958189837361 : Int) * 148119016953 * 148119016953 := rfl
  have hBridge6 : (q11EdgeS002G011082P00LogY * q11EdgeS002G011082P00LogY) = N3.frac (114063755958189837361) (21939243183123101404209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P00LogY ^ 2) = (q11EdgeS002G011082P00LogY * q11EdgeS002G011082P00LogY) := pow_two q11EdgeS002G011082P00LogY
  have hBridge8 : (q11EdgeS002G011082P00LogY ^ 2) = N3.frac (114063755958189837361) (21939243183123101404209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G011082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G011082P00LogH5_exact : hsum (q11EdgeS002G011082P00LogY ^ 2) 5 1 = q11EdgeS002G011082P00LogH5 := by
  have hBridge1 : q11EdgeS002G011082P00LogY = N3.frac (10680063481) (148119016953) := rfl
  have hInt2 : (148119016953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (148119016953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (21939243183123101404209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10680063481 : Int) * (10680063481 : Int) * (21939243183123101404209 : Int) = (114063755958189837361 : Int) * 148119016953 * 148119016953 := rfl
  have hBridge6 : (q11EdgeS002G011082P00LogY * q11EdgeS002G011082P00LogY) = N3.frac (114063755958189837361) (21939243183123101404209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P00LogY ^ 2) = (q11EdgeS002G011082P00LogY * q11EdgeS002G011082P00LogY) := pow_two q11EdgeS002G011082P00LogY
  have hBridge8 : (q11EdgeS002G011082P00LogY ^ 2) = N3.frac (114063755958189837361) (21939243183123101404209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (21939243183123101404209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (114063755958189837361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 21939243183123101404209 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G011082P00LogY ^ 2) * q11EdgeS002G011082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G011082P00LogY ^ 2) * q11EdgeS002G011082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G011082P00LogY ^ 2) * q11EdgeS002G011082P00LogH6)) = q11EdgeS002G011082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082P00LogY ^ 2) 5 0 q11EdgeS002G011082P00LogH6 q11EdgeS002G011082P00LogH5 q11EdgeS002G011082P00LogH6_exact hBridge32
theorem q11EdgeS002G011082P00LogH4_exact : hsum (q11EdgeS002G011082P00LogY ^ 2) 4 2 = q11EdgeS002G011082P00LogH4 := by
  have hBridge1 : q11EdgeS002G011082P00LogY = N3.frac (10680063481) (148119016953) := rfl
  have hInt2 : (148119016953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (148119016953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (21939243183123101404209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10680063481 : Int) * (10680063481 : Int) * (21939243183123101404209 : Int) = (114063755958189837361 : Int) * 148119016953 * 148119016953 := rfl
  have hBridge6 : (q11EdgeS002G011082P00LogY * q11EdgeS002G011082P00LogY) = N3.frac (114063755958189837361) (21939243183123101404209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P00LogY ^ 2) = (q11EdgeS002G011082P00LogY * q11EdgeS002G011082P00LogY) := pow_two q11EdgeS002G011082P00LogY
  have hBridge8 : (q11EdgeS002G011082P00LogY ^ 2) = N3.frac (114063755958189837361) (21939243183123101404209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P00LogH4 = N3.frac (2992077145900960789908) (26814630557150457271811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (21939243183123101404209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (241331675014354115446299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (114063755958189837361 : Int) * (1 : Int) * (241331675014354115446299 : Int) = (114063755958189837361 : Int) * 21939243183123101404209 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G011082P00LogY ^ 2) * q11EdgeS002G011082P00LogH5) = N3.frac (114063755958189837361) (241331675014354115446299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (241331675014354115446299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26814630557150457271811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 241331675014354115446299 + (114063755958189837361 : Int) * 9) * (26814630557150457271811 : Int) = (2992077145900960789908 : Int) * 9 * 241331675014354115446299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G011082P00LogY ^ 2) * q11EdgeS002G011082P00LogH5)) = N3.frac (2992077145900960789908) (26814630557150457271811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26814630557150457271811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26814630557150457271811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2992077145900960789908 : Int) * 26814630557150457271811 = (2992077145900960789908 : Int) * 26814630557150457271811 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G011082P00LogY ^ 2) * q11EdgeS002G011082P00LogH5)) = q11EdgeS002G011082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082P00LogY ^ 2) 4 1 q11EdgeS002G011082P00LogH5 q11EdgeS002G011082P00LogH4 q11EdgeS002G011082P00LogH5_exact hBridge32
theorem q11EdgeS002G011082P00LogH3_exact : hsum (q11EdgeS002G011082P00LogY ^ 2) 3 3 = q11EdgeS002G011082P00LogH3 := by
  have hBridge1 : q11EdgeS002G011082P00LogY = N3.frac (10680063481) (148119016953) := rfl
  have hInt2 : (148119016953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (148119016953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (21939243183123101404209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10680063481 : Int) * (10680063481 : Int) * (21939243183123101404209 : Int) = (114063755958189837361 : Int) * 148119016953 * 148119016953 := rfl
  have hBridge6 : (q11EdgeS002G011082P00LogY * q11EdgeS002G011082P00LogY) = N3.frac (114063755958189837361) (21939243183123101404209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P00LogY ^ 2) = (q11EdgeS002G011082P00LogY * q11EdgeS002G011082P00LogY) := pow_two q11EdgeS002G011082P00LogY
  have hBridge8 : (q11EdgeS002G011082P00LogY ^ 2) = N3.frac (114063755958189837361) (21939243183123101404209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P00LogH3 = N3.frac (196893904520191483599364198677236160521174005) (1372682968204164353988633762637271908349055831) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082P00LogH4 = N3.frac (2992077145900960789908) (26814630557150457271811) := rfl
  have hInt19 : (21939243183123101404209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26814630557150457271811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (196097566886309193426947680376753129764150833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (114063755958189837361 : Int) * (2992077145900960789908 : Int) * (196097566886309193426947680376753129764150833 : Int) = (113762519126041453202359757211861536717596 : Int) * 21939243183123101404209 * 26814630557150457271811 := rfl
  have hBridge23 : ((q11EdgeS002G011082P00LogY ^ 2) * q11EdgeS002G011082P00LogH4) = N3.frac (113762519126041453202359757211861536717596) (196097566886309193426947680376753129764150833) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (196097566886309193426947680376753129764150833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1372682968204164353988633762637271908349055831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 196097566886309193426947680376753129764150833 + (113762519126041453202359757211861536717596 : Int) * 7) * (1372682968204164353988633762637271908349055831 : Int) = (196893904520191483599364198677236160521174005 : Int) * 7 * 196097566886309193426947680376753129764150833 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G011082P00LogY ^ 2) * q11EdgeS002G011082P00LogH4)) = N3.frac (196893904520191483599364198677236160521174005) (1372682968204164353988633762637271908349055831) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1372682968204164353988633762637271908349055831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1372682968204164353988633762637271908349055831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (196893904520191483599364198677236160521174005 : Int) * 1372682968204164353988633762637271908349055831 = (196893904520191483599364198677236160521174005 : Int) * 1372682968204164353988633762637271908349055831 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G011082P00LogY ^ 2) * q11EdgeS002G011082P00LogH4)) = q11EdgeS002G011082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082P00LogY ^ 2) 3 2 q11EdgeS002G011082P00LogH4 q11EdgeS002G011082P00LogH3 q11EdgeS002G011082P00LogH4_exact hBridge32
theorem q11EdgeS002G011082P00LogH2_exact : hsum (q11EdgeS002G011082P00LogY ^ 2) 2 4 = q11EdgeS002G011082P00LogH2 := by
  have hBridge1 : q11EdgeS002G011082P00LogY = N3.frac (10680063481) (148119016953) := rfl
  have hInt2 : (148119016953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (148119016953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (21939243183123101404209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10680063481 : Int) * (10680063481 : Int) * (21939243183123101404209 : Int) = (114063755958189837361 : Int) * 148119016953 * 148119016953 := rfl
  have hBridge6 : (q11EdgeS002G011082P00LogY * q11EdgeS002G011082P00LogY) = N3.frac (114063755958189837361) (21939243183123101404209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P00LogY ^ 2) = (q11EdgeS002G011082P00LogY * q11EdgeS002G011082P00LogY) := pow_two q11EdgeS002G011082P00LogY
  have hBridge8 : (q11EdgeS002G011082P00LogY ^ 2) = N3.frac (114063755958189837361) (21939243183123101404209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P00LogH2 = N3.frac (30227917744136629017816137550022550332692373655799170915954094396704) (150578127263811988781882214337004159915852496478959339983577196963395) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082P00LogH3 = N3.frac (196893904520191483599364198677236160521174005) (1372682968204164353988633762637271908349055831) := rfl
  have hInt19 : (21939243183123101404209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1372682968204164353988633762637271908349055831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30115625452762397756376442867400831983170499295791867996715439392679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (114063755958189837361 : Int) * (196893904520191483599364198677236160521174005 : Int) * (30115625452762397756376442867400831983170499295791867996715439392679 : Int) = (22458458274846252287938936524343669904374872001460583847731000805 : Int) * 21939243183123101404209 * 1372682968204164353988633762637271908349055831 := rfl
  have hBridge23 : ((q11EdgeS002G011082P00LogY ^ 2) * q11EdgeS002G011082P00LogH3) = N3.frac (22458458274846252287938936524343669904374872001460583847731000805) (30115625452762397756376442867400831983170499295791867996715439392679) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30115625452762397756376442867400831983170499295791867996715439392679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (150578127263811988781882214337004159915852496478959339983577196963395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 30115625452762397756376442867400831983170499295791867996715439392679 + (22458458274846252287938936524343669904374872001460583847731000805 : Int) * 5) * (150578127263811988781882214337004159915852496478959339983577196963395 : Int) = (30227917744136629017816137550022550332692373655799170915954094396704 : Int) * 5 * 30115625452762397756376442867400831983170499295791867996715439392679 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G011082P00LogY ^ 2) * q11EdgeS002G011082P00LogH3)) = N3.frac (30227917744136629017816137550022550332692373655799170915954094396704) (150578127263811988781882214337004159915852496478959339983577196963395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (150578127263811988781882214337004159915852496478959339983577196963395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (150578127263811988781882214337004159915852496478959339983577196963395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30227917744136629017816137550022550332692373655799170915954094396704 : Int) * 150578127263811988781882214337004159915852496478959339983577196963395 = (30227917744136629017816137550022550332692373655799170915954094396704 : Int) * 150578127263811988781882214337004159915852496478959339983577196963395 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G011082P00LogY ^ 2) * q11EdgeS002G011082P00LogH3)) = q11EdgeS002G011082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082P00LogY ^ 2) 2 3 q11EdgeS002G011082P00LogH3 q11EdgeS002G011082P00LogH2 q11EdgeS002G011082P00LogH3_exact hBridge32
theorem q11EdgeS002G011082P00LogH1_exact : hsum (q11EdgeS002G011082P00LogY ^ 2) 1 5 = q11EdgeS002G011082P00LogH1 := by
  have hBridge1 : q11EdgeS002G011082P00LogY = N3.frac (10680063481) (148119016953) := rfl
  have hInt2 : (148119016953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (148119016953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (21939243183123101404209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10680063481 : Int) * (10680063481 : Int) * (21939243183123101404209 : Int) = (114063755958189837361 : Int) * 148119016953 * 148119016953 := rfl
  have hBridge6 : (q11EdgeS002G011082P00LogY * q11EdgeS002G011082P00LogY) = N3.frac (114063755958189837361) (21939243183123101404209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P00LogY ^ 2) = (q11EdgeS002G011082P00LogY * q11EdgeS002G011082P00LogY) := pow_two q11EdgeS002G011082P00LogY
  have hBridge8 : (q11EdgeS002G011082P00LogY ^ 2) = N3.frac (114063755958189837361) (21939243183123101404209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P00LogH1 = N3.frac (1104637960532701435521136235655590122462559457586027151669973586458417961717450212265101329) (3303570152100029996385918607611282036079436261045456036264753473408406246231431095271929555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082P00LogH2 = N3.frac (30227917744136629017816137550022550332692373655799170915954094396704) (150578127263811988781882214337004159915852496478959339983577196963395) := rfl
  have hInt19 : (21939243183123101404209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (150578127263811988781882214337004159915852496478959339983577196963395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3303570152100029996385918607611282036079436261045456036264753473408406246231431095271929555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (114063755958189837361 : Int) * (30227917744136629017816137550022550332692373655799170915954094396704 : Int) * (3303570152100029996385918607611282036079436261045456036264753473408406246231431095271929555 : Int) = (3447909832691436725830033118496110436080703904208472915055761988949212973639847174458144 : Int) * 21939243183123101404209 * 150578127263811988781882214337004159915852496478959339983577196963395 := rfl
  have hBridge23 : ((q11EdgeS002G011082P00LogY ^ 2) * q11EdgeS002G011082P00LogH2) = N3.frac (3447909832691436725830033118496110436080703904208472915055761988949212973639847174458144) (3303570152100029996385918607611282036079436261045456036264753473408406246231431095271929555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3303570152100029996385918607611282036079436261045456036264753473408406246231431095271929555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3303570152100029996385918607611282036079436261045456036264753473408406246231431095271929555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3303570152100029996385918607611282036079436261045456036264753473408406246231431095271929555 + (3447909832691436725830033118496110436080703904208472915055761988949212973639847174458144 : Int) * 3) * (3303570152100029996385918607611282036079436261045456036264753473408406246231431095271929555 : Int) = (1104637960532701435521136235655590122462559457586027151669973586458417961717450212265101329 : Int) * 3 * 3303570152100029996385918607611282036079436261045456036264753473408406246231431095271929555 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G011082P00LogY ^ 2) * q11EdgeS002G011082P00LogH2)) = N3.frac (1104637960532701435521136235655590122462559457586027151669973586458417961717450212265101329) (3303570152100029996385918607611282036079436261045456036264753473408406246231431095271929555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3303570152100029996385918607611282036079436261045456036264753473408406246231431095271929555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3303570152100029996385918607611282036079436261045456036264753473408406246231431095271929555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1104637960532701435521136235655590122462559457586027151669973586458417961717450212265101329 : Int) * 3303570152100029996385918607611282036079436261045456036264753473408406246231431095271929555 = (1104637960532701435521136235655590122462559457586027151669973586458417961717450212265101329 : Int) * 3303570152100029996385918607611282036079436261045456036264753473408406246231431095271929555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G011082P00LogY ^ 2) * q11EdgeS002G011082P00LogH2)) = q11EdgeS002G011082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082P00LogY ^ 2) 1 4 q11EdgeS002G011082P00LogH2 q11EdgeS002G011082P00LogH1 q11EdgeS002G011082P00LogH2_exact hBridge32
theorem q11EdgeS002G011082P00LogH0_exact : hsum (q11EdgeS002G011082P00LogY ^ 2) 0 6 = q11EdgeS002G011082P00LogH0 := by
  have hBridge1 : q11EdgeS002G011082P00LogY = N3.frac (10680063481) (148119016953) := rfl
  have hInt2 : (148119016953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (148119016953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (21939243183123101404209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10680063481 : Int) * (10680063481 : Int) * (21939243183123101404209 : Int) = (114063755958189837361 : Int) * 148119016953 * 148119016953 := rfl
  have hBridge6 : (q11EdgeS002G011082P00LogY * q11EdgeS002G011082P00LogY) = N3.frac (114063755958189837361) (21939243183123101404209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P00LogY ^ 2) = (q11EdgeS002G011082P00LogY * q11EdgeS002G011082P00LogY) := pow_two q11EdgeS002G011082P00LogY
  have hBridge8 : (q11EdgeS002G011082P00LogY ^ 2) = N3.frac (114063755958189837361) (21939243183123101404209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P00LogH0 = N3.frac (72603828094181884950706779958344209353647205977792548413479081191240961266826025046498629059176717718772123449764) (72477828939429530356931732852014799099617462930496645001551501749093914892397329047534719803009574953921428496995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082P00LogH1 = N3.frac (1104637960532701435521136235655590122462559457586027151669973586458417961717450212265101329) (3303570152100029996385918607611282036079436261045456036264753473408406246231431095271929555) := rfl
  have hInt19 : (21939243183123101404209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3303570152100029996385918607611282036079436261045456036264753473408406246231431095271929555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72477828939429530356931732852014799099617462930496645001551501749093914892397329047534719803009574953921428496995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (114063755958189837361 : Int) * (1104637960532701435521136235655590122462559457586027151669973586458417961717450212265101329 : Int) * (72477828939429530356931732852014799099617462930496645001551501749093914892397329047534719803009574953921428496995 : Int) = (125999154752354593775047106329410254029743047295903411927579442147046374428695998963909256167142764850694952769 : Int) * 21939243183123101404209 * 3303570152100029996385918607611282036079436261045456036264753473408406246231431095271929555 := rfl
  have hBridge23 : ((q11EdgeS002G011082P00LogY ^ 2) * q11EdgeS002G011082P00LogH1) = N3.frac (125999154752354593775047106329410254029743047295903411927579442147046374428695998963909256167142764850694952769) (72477828939429530356931732852014799099617462930496645001551501749093914892397329047534719803009574953921428496995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72477828939429530356931732852014799099617462930496645001551501749093914892397329047534719803009574953921428496995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (72477828939429530356931732852014799099617462930496645001551501749093914892397329047534719803009574953921428496995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 72477828939429530356931732852014799099617462930496645001551501749093914892397329047534719803009574953921428496995 + (125999154752354593775047106329410254029743047295903411927579442147046374428695998963909256167142764850694952769 : Int) * 1) * (72477828939429530356931732852014799099617462930496645001551501749093914892397329047534719803009574953921428496995 : Int) = (72603828094181884950706779958344209353647205977792548413479081191240961266826025046498629059176717718772123449764 : Int) * 1 * 72477828939429530356931732852014799099617462930496645001551501749093914892397329047534719803009574953921428496995 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G011082P00LogY ^ 2) * q11EdgeS002G011082P00LogH1)) = N3.frac (72603828094181884950706779958344209353647205977792548413479081191240961266826025046498629059176717718772123449764) (72477828939429530356931732852014799099617462930496645001551501749093914892397329047534719803009574953921428496995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (72477828939429530356931732852014799099617462930496645001551501749093914892397329047534719803009574953921428496995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (72477828939429530356931732852014799099617462930496645001551501749093914892397329047534719803009574953921428496995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (72603828094181884950706779958344209353647205977792548413479081191240961266826025046498629059176717718772123449764 : Int) * 72477828939429530356931732852014799099617462930496645001551501749093914892397329047534719803009574953921428496995 = (72603828094181884950706779958344209353647205977792548413479081191240961266826025046498629059176717718772123449764 : Int) * 72477828939429530356931732852014799099617462930496645001551501749093914892397329047534719803009574953921428496995 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G011082P00LogY ^ 2) * q11EdgeS002G011082P00LogH1)) = q11EdgeS002G011082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082P00LogY ^ 2) 0 5 q11EdgeS002G011082P00LogH1 q11EdgeS002G011082P00LogH0 q11EdgeS002G011082P00LogH1_exact hBridge32
theorem q11EdgeS002G011082P00LogP0_exact : (q11EdgeS002G011082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G011082P00LogP0 := by
  have hBridge1 : q11EdgeS002G011082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G011082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G011082P00LogP1_exact : (q11EdgeS002G011082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G011082P00LogP1 := by
  have hBridge1 : q11EdgeS002G011082P00LogP1 = N3.frac (114063755958189837361) (21939243183123101404209) := rfl
  have hBridge2 : q11EdgeS002G011082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G011082P00LogY = N3.frac (10680063481) (148119016953) := rfl
  have hInt4 : (148119016953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148119016953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (21939243183123101404209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10680063481 : Int) * (10680063481 : Int) * (21939243183123101404209 : Int) = (114063755958189837361 : Int) * 148119016953 * 148119016953 := rfl
  have hBridge8 : (q11EdgeS002G011082P00LogY * q11EdgeS002G011082P00LogY) = N3.frac (114063755958189837361) (21939243183123101404209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P00LogY ^ 2) = (q11EdgeS002G011082P00LogY * q11EdgeS002G011082P00LogY) := pow_two q11EdgeS002G011082P00LogY
  have hBridge10 : (q11EdgeS002G011082P00LogY ^ 2) = N3.frac (114063755958189837361) (21939243183123101404209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (21939243183123101404209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21939243183123101404209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (114063755958189837361 : Int) * (21939243183123101404209 : Int) = (114063755958189837361 : Int) * 1 * 21939243183123101404209 := rfl
  have hBridge15 : (q11EdgeS002G011082P00LogP0 * (q11EdgeS002G011082P00LogY ^ 2)) = N3.frac (114063755958189837361) (21939243183123101404209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21939243183123101404209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21939243183123101404209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (114063755958189837361 : Int) * 21939243183123101404209 = (114063755958189837361 : Int) * 21939243183123101404209 := rfl
  have hBridge19 : (q11EdgeS002G011082P00LogP0 * (q11EdgeS002G011082P00LogY ^ 2)) = q11EdgeS002G011082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P00LogY ^ 2) 0 q11EdgeS002G011082P00LogP0 q11EdgeS002G011082P00LogP1 q11EdgeS002G011082P00LogP0_exact hBridge19
theorem q11EdgeS002G011082P00LogP2_exact : (q11EdgeS002G011082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G011082P00LogP2 := by
  have hBridge1 : q11EdgeS002G011082P00LogP2 = N3.frac (13010540423289487622597665531899631444321) (481330391448213474775235215470212227602915681) := rfl
  have hBridge2 : q11EdgeS002G011082P00LogP1 = N3.frac (114063755958189837361) (21939243183123101404209) := rfl
  have hBridge3 : q11EdgeS002G011082P00LogY = N3.frac (10680063481) (148119016953) := rfl
  have hInt4 : (148119016953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148119016953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (21939243183123101404209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10680063481 : Int) * (10680063481 : Int) * (21939243183123101404209 : Int) = (114063755958189837361 : Int) * 148119016953 * 148119016953 := rfl
  have hBridge8 : (q11EdgeS002G011082P00LogY * q11EdgeS002G011082P00LogY) = N3.frac (114063755958189837361) (21939243183123101404209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P00LogY ^ 2) = (q11EdgeS002G011082P00LogY * q11EdgeS002G011082P00LogY) := pow_two q11EdgeS002G011082P00LogY
  have hBridge10 : (q11EdgeS002G011082P00LogY ^ 2) = N3.frac (114063755958189837361) (21939243183123101404209) := hBridge9.trans hBridge8
  have hInt11 : (21939243183123101404209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (21939243183123101404209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (481330391448213474775235215470212227602915681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (114063755958189837361 : Int) * (114063755958189837361 : Int) * (481330391448213474775235215470212227602915681 : Int) = (13010540423289487622597665531899631444321 : Int) * 21939243183123101404209 * 21939243183123101404209 := rfl
  have hBridge15 : (q11EdgeS002G011082P00LogP1 * (q11EdgeS002G011082P00LogY ^ 2)) = N3.frac (13010540423289487622597665531899631444321) (481330391448213474775235215470212227602915681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (481330391448213474775235215470212227602915681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (481330391448213474775235215470212227602915681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13010540423289487622597665531899631444321 : Int) * 481330391448213474775235215470212227602915681 = (13010540423289487622597665531899631444321 : Int) * 481330391448213474775235215470212227602915681 := rfl
  have hBridge19 : (q11EdgeS002G011082P00LogP1 * (q11EdgeS002G011082P00LogY ^ 2)) = q11EdgeS002G011082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P00LogY ^ 2) 1 q11EdgeS002G011082P00LogP1 q11EdgeS002G011082P00LogP2 q11EdgeS002G011082P00LogP1_exact hBridge19
theorem q11EdgeS002G011082P00LogP3_exact : (q11EdgeS002G011082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G011082P00LogP3 := by
  have hBridge1 : q11EdgeS002G011082P00LogP3 = N3.frac (1484031107726256022429982826520423930004510096364780517076881) (10560024509410191421067064382075616409683162090732213453393725501329) := rfl
  have hBridge2 : q11EdgeS002G011082P00LogP2 = N3.frac (13010540423289487622597665531899631444321) (481330391448213474775235215470212227602915681) := rfl
  have hBridge3 : q11EdgeS002G011082P00LogY = N3.frac (10680063481) (148119016953) := rfl
  have hInt4 : (148119016953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148119016953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (21939243183123101404209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10680063481 : Int) * (10680063481 : Int) * (21939243183123101404209 : Int) = (114063755958189837361 : Int) * 148119016953 * 148119016953 := rfl
  have hBridge8 : (q11EdgeS002G011082P00LogY * q11EdgeS002G011082P00LogY) = N3.frac (114063755958189837361) (21939243183123101404209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P00LogY ^ 2) = (q11EdgeS002G011082P00LogY * q11EdgeS002G011082P00LogY) := pow_two q11EdgeS002G011082P00LogY
  have hBridge10 : (q11EdgeS002G011082P00LogY ^ 2) = N3.frac (114063755958189837361) (21939243183123101404209) := hBridge9.trans hBridge8
  have hInt11 : (481330391448213474775235215470212227602915681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (21939243183123101404209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10560024509410191421067064382075616409683162090732213453393725501329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13010540423289487622597665531899631444321 : Int) * (114063755958189837361 : Int) * (10560024509410191421067064382075616409683162090732213453393725501329 : Int) = (1484031107726256022429982826520423930004510096364780517076881 : Int) * 481330391448213474775235215470212227602915681 * 21939243183123101404209 := rfl
  have hBridge15 : (q11EdgeS002G011082P00LogP2 * (q11EdgeS002G011082P00LogY ^ 2)) = N3.frac (1484031107726256022429982826520423930004510096364780517076881) (10560024509410191421067064382075616409683162090732213453393725501329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10560024509410191421067064382075616409683162090732213453393725501329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10560024509410191421067064382075616409683162090732213453393725501329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1484031107726256022429982826520423930004510096364780517076881 : Int) * 10560024509410191421067064382075616409683162090732213453393725501329 = (1484031107726256022429982826520423930004510096364780517076881 : Int) * 10560024509410191421067064382075616409683162090732213453393725501329 := rfl
  have hBridge19 : (q11EdgeS002G011082P00LogP2 * (q11EdgeS002G011082P00LogY ^ 2)) = q11EdgeS002G011082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P00LogY ^ 2) 2 q11EdgeS002G011082P00LogP2 q11EdgeS002G011082P00LogP3 q11EdgeS002G011082P00LogP2_exact hBridge19
theorem q11EdgeS002G011082P00LogP4_exact : (q11EdgeS002G011082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G011082P00LogP4 := by
  have hBridge1 : q11EdgeS002G011082P00LogP4 = N3.frac (169274162106049799760613994420065150201799671562572692760882151534513088523151041) (231678945731690415330960525728583415517259166359031981764021672161109009475970492395693761) := rfl
  have hBridge2 : q11EdgeS002G011082P00LogP3 = N3.frac (1484031107726256022429982826520423930004510096364780517076881) (10560024509410191421067064382075616409683162090732213453393725501329) := rfl
  have hBridge3 : q11EdgeS002G011082P00LogY = N3.frac (10680063481) (148119016953) := rfl
  have hInt4 : (148119016953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148119016953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (21939243183123101404209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10680063481 : Int) * (10680063481 : Int) * (21939243183123101404209 : Int) = (114063755958189837361 : Int) * 148119016953 * 148119016953 := rfl
  have hBridge8 : (q11EdgeS002G011082P00LogY * q11EdgeS002G011082P00LogY) = N3.frac (114063755958189837361) (21939243183123101404209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P00LogY ^ 2) = (q11EdgeS002G011082P00LogY * q11EdgeS002G011082P00LogY) := pow_two q11EdgeS002G011082P00LogY
  have hBridge10 : (q11EdgeS002G011082P00LogY ^ 2) = N3.frac (114063755958189837361) (21939243183123101404209) := hBridge9.trans hBridge8
  have hInt11 : (10560024509410191421067064382075616409683162090732213453393725501329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (21939243183123101404209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (231678945731690415330960525728583415517259166359031981764021672161109009475970492395693761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1484031107726256022429982826520423930004510096364780517076881 : Int) * (114063755958189837361 : Int) * (231678945731690415330960525728583415517259166359031981764021672161109009475970492395693761 : Int) = (169274162106049799760613994420065150201799671562572692760882151534513088523151041 : Int) * 10560024509410191421067064382075616409683162090732213453393725501329 * 21939243183123101404209 := rfl
  have hBridge15 : (q11EdgeS002G011082P00LogP3 * (q11EdgeS002G011082P00LogY ^ 2)) = N3.frac (169274162106049799760613994420065150201799671562572692760882151534513088523151041) (231678945731690415330960525728583415517259166359031981764021672161109009475970492395693761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (231678945731690415330960525728583415517259166359031981764021672161109009475970492395693761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (231678945731690415330960525728583415517259166359031981764021672161109009475970492395693761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (169274162106049799760613994420065150201799671562572692760882151534513088523151041 : Int) * 231678945731690415330960525728583415517259166359031981764021672161109009475970492395693761 = (169274162106049799760613994420065150201799671562572692760882151534513088523151041 : Int) * 231678945731690415330960525728583415517259166359031981764021672161109009475970492395693761 := rfl
  have hBridge19 : (q11EdgeS002G011082P00LogP3 * (q11EdgeS002G011082P00LogY ^ 2)) = q11EdgeS002G011082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P00LogY ^ 2) 3 q11EdgeS002G011082P00LogP3 q11EdgeS002G011082P00LogP4 q11EdgeS002G011082P00LogP3_exact hBridge19
theorem q11EdgeS002G011082P00LogP5_exact : (q11EdgeS002G011082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G011082P00LogP5 := by
  have hBridge1 : q11EdgeS002G011082P00LogP5 = N3.frac (19308046716491530235509140175891018423519066083080222420812280527795065815340865038942846659027842801) (5082860730817135895161446200011427469323822075645219259849066356429962862583708790346590739431840321443840440049) := rfl
  have hBridge2 : q11EdgeS002G011082P00LogP4 = N3.frac (169274162106049799760613994420065150201799671562572692760882151534513088523151041) (231678945731690415330960525728583415517259166359031981764021672161109009475970492395693761) := rfl
  have hBridge3 : q11EdgeS002G011082P00LogY = N3.frac (10680063481) (148119016953) := rfl
  have hInt4 : (148119016953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148119016953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (21939243183123101404209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10680063481 : Int) * (10680063481 : Int) * (21939243183123101404209 : Int) = (114063755958189837361 : Int) * 148119016953 * 148119016953 := rfl
  have hBridge8 : (q11EdgeS002G011082P00LogY * q11EdgeS002G011082P00LogY) = N3.frac (114063755958189837361) (21939243183123101404209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P00LogY ^ 2) = (q11EdgeS002G011082P00LogY * q11EdgeS002G011082P00LogY) := pow_two q11EdgeS002G011082P00LogY
  have hBridge10 : (q11EdgeS002G011082P00LogY ^ 2) = N3.frac (114063755958189837361) (21939243183123101404209) := hBridge9.trans hBridge8
  have hInt11 : (231678945731690415330960525728583415517259166359031981764021672161109009475970492395693761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (21939243183123101404209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5082860730817135895161446200011427469323822075645219259849066356429962862583708790346590739431840321443840440049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (169274162106049799760613994420065150201799671562572692760882151534513088523151041 : Int) * (114063755958189837361 : Int) * (5082860730817135895161446200011427469323822075645219259849066356429962862583708790346590739431840321443840440049 : Int) = (19308046716491530235509140175891018423519066083080222420812280527795065815340865038942846659027842801 : Int) * 231678945731690415330960525728583415517259166359031981764021672161109009475970492395693761 * 21939243183123101404209 := rfl
  have hBridge15 : (q11EdgeS002G011082P00LogP4 * (q11EdgeS002G011082P00LogY ^ 2)) = N3.frac (19308046716491530235509140175891018423519066083080222420812280527795065815340865038942846659027842801) (5082860730817135895161446200011427469323822075645219259849066356429962862583708790346590739431840321443840440049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5082860730817135895161446200011427469323822075645219259849066356429962862583708790346590739431840321443840440049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5082860730817135895161446200011427469323822075645219259849066356429962862583708790346590739431840321443840440049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19308046716491530235509140175891018423519066083080222420812280527795065815340865038942846659027842801 : Int) * 5082860730817135895161446200011427469323822075645219259849066356429962862583708790346590739431840321443840440049 = (19308046716491530235509140175891018423519066083080222420812280527795065815340865038942846659027842801 : Int) * 5082860730817135895161446200011427469323822075645219259849066356429962862583708790346590739431840321443840440049 := rfl
  have hBridge19 : (q11EdgeS002G011082P00LogP4 * (q11EdgeS002G011082P00LogY ^ 2)) = q11EdgeS002G011082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P00LogY ^ 2) 4 q11EdgeS002G011082P00LogP4 q11EdgeS002G011082P00LogP5 q11EdgeS002G011082P00LogP4_exact hBridge19
theorem q11EdgeS002G011082P00LogP6_exact : (q11EdgeS002G011082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G011082P00LogP6 := by
  have hBridge1 : q11EdgeS002G011082P00LogP6 = N3.frac (2202348328699218507391816298180007084326730868021660682982288502427511857809377024829796650759617571020028670860864688161) (111514117639343954000867734616715916864442218885924604742430734179805822671756946570014392945269734169201200262099546128470772380766241) := rfl
  have hBridge2 : q11EdgeS002G011082P00LogP5 = N3.frac (19308046716491530235509140175891018423519066083080222420812280527795065815340865038942846659027842801) (5082860730817135895161446200011427469323822075645219259849066356429962862583708790346590739431840321443840440049) := rfl
  have hBridge3 : q11EdgeS002G011082P00LogY = N3.frac (10680063481) (148119016953) := rfl
  have hInt4 : (148119016953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148119016953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (21939243183123101404209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10680063481 : Int) * (10680063481 : Int) * (21939243183123101404209 : Int) = (114063755958189837361 : Int) * 148119016953 * 148119016953 := rfl
  have hBridge8 : (q11EdgeS002G011082P00LogY * q11EdgeS002G011082P00LogY) = N3.frac (114063755958189837361) (21939243183123101404209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P00LogY ^ 2) = (q11EdgeS002G011082P00LogY * q11EdgeS002G011082P00LogY) := pow_two q11EdgeS002G011082P00LogY
  have hBridge10 : (q11EdgeS002G011082P00LogY ^ 2) = N3.frac (114063755958189837361) (21939243183123101404209) := hBridge9.trans hBridge8
  have hInt11 : (5082860730817135895161446200011427469323822075645219259849066356429962862583708790346590739431840321443840440049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (21939243183123101404209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (111514117639343954000867734616715916864442218885924604742430734179805822671756946570014392945269734169201200262099546128470772380766241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19308046716491530235509140175891018423519066083080222420812280527795065815340865038942846659027842801 : Int) * (114063755958189837361 : Int) * (111514117639343954000867734616715916864442218885924604742430734179805822671756946570014392945269734169201200262099546128470772380766241 : Int) = (2202348328699218507391816298180007084326730868021660682982288502427511857809377024829796650759617571020028670860864688161 : Int) * 5082860730817135895161446200011427469323822075645219259849066356429962862583708790346590739431840321443840440049 * 21939243183123101404209 := rfl
  have hBridge15 : (q11EdgeS002G011082P00LogP5 * (q11EdgeS002G011082P00LogY ^ 2)) = N3.frac (2202348328699218507391816298180007084326730868021660682982288502427511857809377024829796650759617571020028670860864688161) (111514117639343954000867734616715916864442218885924604742430734179805822671756946570014392945269734169201200262099546128470772380766241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (111514117639343954000867734616715916864442218885924604742430734179805822671756946570014392945269734169201200262099546128470772380766241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (111514117639343954000867734616715916864442218885924604742430734179805822671756946570014392945269734169201200262099546128470772380766241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2202348328699218507391816298180007084326730868021660682982288502427511857809377024829796650759617571020028670860864688161 : Int) * 111514117639343954000867734616715916864442218885924604742430734179805822671756946570014392945269734169201200262099546128470772380766241 = (2202348328699218507391816298180007084326730868021660682982288502427511857809377024829796650759617571020028670860864688161 : Int) * 111514117639343954000867734616715916864442218885924604742430734179805822671756946570014392945269734169201200262099546128470772380766241 := rfl
  have hBridge19 : (q11EdgeS002G011082P00LogP5 * (q11EdgeS002G011082P00LogY ^ 2)) = q11EdgeS002G011082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P00LogY ^ 2) 5 q11EdgeS002G011082P00LogP5 q11EdgeS002G011082P00LogP6 q11EdgeS002G011082P00LogP5_exact hBridge19
def q11EdgeS002G011082P00LogPositive : QI := ⟨((1683082125099 : Rat) / 1099511627776), ((1683082125101 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G011082P00LogPositive_exact : logPos q11EdgeS002G011082P00LogArgument q11EdgeS002G011082P00LogK = q11EdgeS002G011082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G011082P00LogArgument q11EdgeS002G011082P00LogK q11EdgeS002G011082P00LogDown q11EdgeS002G011082P00LogUp q11EdgeS002G011082P00LogY q11EdgeS002G011082P00LogH0 q11EdgeS002G011082P00LogP6 q11EdgeS002G011082P00LogPositive
    q11EdgeS002G011082P00LogDown_exact q11EdgeS002G011082P00LogUp_exact q11EdgeS002G011082P00LogY_exact q11EdgeS002G011082P00LogH0_exact q11EdgeS002G011082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P00LogDown = N3.frac (79399540217) (68719476736) := rfl
  have hBridge5 : q11EdgeS002G011082P00LogUp = N3.frac (1270392643473) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G011082P00LogY = N3.frac (10680063481) (148119016953) := rfl
  have hBridge7 : q11EdgeS002G011082P00LogH0 = N3.frac (72603828094181884950706779958344209353647205977792548413479081191240961266826025046498629059176717718772123449764) (72477828939429530356931732852014799099617462930496645001551501749093914892397329047534719803009574953921428496995) := rfl
  have hBridge8 : q11EdgeS002G011082P00LogP6 = N3.frac (2202348328699218507391816298180007084326730868021660682982288502427511857809377024829796650759617571020028670860864688161) (111514117639343954000867734616715916864442218885924604742430734179805822671756946570014392945269734169201200262099546128470772380766241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (79399540217 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79399540216 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G011082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (148119016953 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148119016952 rfl
  have hInt15 : (0 : Int) * 148119016953 ≤ (10680063481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10680063481 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G011082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (148119016953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (72477828939429530356931732852014799099617462930496645001551501749093914892397329047534719803009574953921428496995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10735344773395996617087199479371247068043128127617081621694429598876650732336139152003714505358080053021212261376379714556235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10680063481 : Int) * (72603828094181884950706779958344209353647205977792548413479081191240961266826025046498629059176717718772123449764 : Int) * (10735344773395996617087199479371247068043128127617081621694429598876650732336139152003714505358080053021212261376379714556235 : Int) = (775413493009473778033786965772214691545706138721107093304722423188006567497164126879501335131478650833703783816648234468484 : Int) * 148119016953 * 72477828939429530356931732852014799099617462930496645001551501749093914892397329047534719803009574953921428496995 := rfl
  have hBridge21 : (q11EdgeS002G011082P00LogY * q11EdgeS002G011082P00LogH0) = N3.frac (775413493009473778033786965772214691545706138721107093304722423188006567497164126879501335131478650833703783816648234468484) (10735344773395996617087199479371247068043128127617081621694429598876650732336139152003714505358080053021212261376379714556235) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (10735344773395996617087199479371247068043128127617081621694429598876650732336139152003714505358080053021212261376379714556235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10735344773395996617087199479371247068043128127617081621694429598876650732336139152003714505358080053021212261376379714556235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (775413493009473778033786965772214691545706138721107093304722423188006567497164126879501335131478650833703783816648234468484 : Int) * (10735344773395996617087199479371247068043128127617081621694429598876650732336139152003714505358080053021212261376379714556235 : Int) = (1550826986018947556067573931544429383091412277442214186609444846376013134994328253759002670262957301667407567633296468936968 : Int) * 1 * 10735344773395996617087199479371247068043128127617081621694429598876650732336139152003714505358080053021212261376379714556235 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G011082P00LogY * q11EdgeS002G011082P00LogH0)) = N3.frac (1550826986018947556067573931544429383091412277442214186609444846376013134994328253759002670262957301667407567633296468936968) (10735344773395996617087199479371247068043128127617081621694429598876650732336139152003714505358080053021212261376379714556235) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (148119016953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (111514117639343954000867734616715916864442218885924604742430734179805822671756946570014392945269734169201200262099546128470772380766241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (16517361481120823462452580160404049847229255622053203302923922114406895198566078923299477070114411356565715952089870716376567850231719021809083673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10680063481 : Int) * (2202348328699218507391816298180007084326730868021660682982288502427511857809377024829796650759617571020028670860864688161 : Int) * (16517361481120823462452580160404049847229255622053203302923922114406895198566078923299477070114411356565715952089870716376567850231719021809083673 : Int) = (23521219957781907814034665804452900425639205815673568977292657604582249242284392222245141450433902529776932127234089788110749148441 : Int) * 148119016953 * 111514117639343954000867734616715916864442218885924604742430734179805822671756946570014392945269734169201200262099546128470772380766241 := rfl
  have hBridge31 : (q11EdgeS002G011082P00LogY * q11EdgeS002G011082P00LogP6) = N3.frac (23521219957781907814034665804452900425639205815673568977292657604582249242284392222245141450433902529776932127234089788110749148441) (16517361481120823462452580160404049847229255622053203302923922114406895198566078923299477070114411356565715952089870716376567850231719021809083673) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (148119016953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (148119016953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (21939243183123101404209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (10680063481 : Int) * (10680063481 : Int) * (21939243183123101404209 : Int) = (114063755958189837361 : Int) * 148119016953 * 148119016953 := rfl
  have hBridge36 : (q11EdgeS002G011082P00LogY * q11EdgeS002G011082P00LogY) = N3.frac (114063755958189837361) (21939243183123101404209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G011082P00LogY ^ 2) = (q11EdgeS002G011082P00LogY * q11EdgeS002G011082P00LogY) := pow_two q11EdgeS002G011082P00LogY
  have hBridge38 : (q11EdgeS002G011082P00LogY ^ 2) = N3.frac (114063755958189837361) (21939243183123101404209) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (21939243183123101404209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (21939243183123101404209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 21939243183123101404209 - (114063755958189837361 : Int) * 1) * (21939243183123101404209 : Int) = (21825179427164911566848 : Int) * 1 * 21939243183123101404209 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G011082P00LogY ^ 2)) = N3.frac (21825179427164911566848) (21939243183123101404209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (16517361481120823462452580160404049847229255622053203302923922114406895198566078923299477070114411356565715952089870716376567850231719021809083673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (21939243183123101404209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (16431486491116379091177867089242716542703798875120857465333609377150759408552031794832630559626370382490213058414757432628765448066988704117293056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (21825179427164911566848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (23521219957781907814034665804452900425639205815673568977292657604582249242284392222245141450433902529776932127234089788110749148441 : Int) * 21939243183123101404209 * (16431486491116379091177867089242716542703798875120857465333609377150759408552031794832630559626370382490213058414757432628765448066988704117293056 : Int) = (23521219957781907814034665804452900425639205815673568977292657604582249242284392222245141450433902529776932127234089788110749148441 : Int) * 16517361481120823462452580160404049847229255622053203302923922114406895198566078923299477070114411356565715952089870716376567850231719021809083673 * (21825179427164911566848 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G011082P00LogY * q11EdgeS002G011082P00LogP6) / ((1 : Rat) - (q11EdgeS002G011082P00LogY ^ 2))) = N3.frac (23521219957781907814034665804452900425639205815673568977292657604582249242284392222245141450433902529776932127234089788110749148441) (16431486491116379091177867089242716542703798875120857465333609377150759408552031794832630559626370382490213058414757432628765448066988704117293056) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (16431486491116379091177867089242716542703798875120857465333609377150759408552031794832630559626370382490213058414757432628765448066988704117293056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8215743245558189545588933544621358271351899437560428732666804688575379704276015897416315279813185191245106529207378716314382724033494352058646528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (23521219957781907814034665804452900425639205815673568977292657604582249242284392222245141450433902529776932127234089788110749148441 : Int) * (8215743245558189545588933544621358271351899437560428732666804688575379704276015897416315279813185191245106529207378716314382724033494352058646528 : Int) = (23521219957781907814034665804452900425639205815673568977292657604582249242284392222245141450433902529776932127234089788110749148441 : Int) * 1 * 16431486491116379091177867089242716542703798875120857465333609377150759408552031794832630559626370382490213058414757432628765448066988704117293056 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G011082P00LogY * q11EdgeS002G011082P00LogP6) / ((1 : Rat) - (q11EdgeS002G011082P00LogY ^ 2)))) = N3.frac (23521219957781907814034665804452900425639205815673568977292657604582249242284392222245141450433902529776932127234089788110749148441) (8215743245558189545588933544621358271351899437560428732666804688575379704276015897416315279813185191245106529207378716314382724033494352058646528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G011082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G011082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G011082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G011082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1270392643473 : Int) * 68719476736 - (79399540217 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge70 : (q11EdgeS002G011082P00LogUp - q11EdgeS002G011082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1270392643472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (79399540217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 68719476736 * (1270392643472 : Int) = (1 : Int) * 1099511627776 * (79399540217 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G011082P00LogUp - q11EdgeS002G011082P00LogDown) / q11EdgeS002G011082P00LogDown) = N3.frac (1) (1270392643472) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (10735344773395996617087199479371247068043128127617081621694429598876650732336139152003714505358080053021212261376379714556235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (8215743245558189545588933544621358271351899437560428732666804688575379704276015897416315279813185191245106529207378716314382724033494352058646528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3163061149539902975051739414679222934470481283460765062076719805101521186146266120505281382728076298629366013744840805781037348752895325542578913280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1550826986018947556067573931544429383091412277442214186609444846376013134994328253759002670262957301667407567633296468936968 : Int) * 8215743245558189545588933544621358271351899437560428732666804688575379704276015897416315279813185191245106529207378716314382724033494352058646528 - (23521219957781907814034665804452900425639205815673568977292657604582249242284392222245141450433902529776932127234089788110749148441 : Int) * 10735344773395996617087199479371247068043128127617081621694429598876650732336139152003714505358080053021212261376379714556235) * (3163061149539902975051739414679222934470481283460765062076719805101521186146266120505281382728076298629366013744840805781037348752895325542578913280 : Int) = (456935542609755096234524863887224007792359152874668904034389777002116791997374701408837430553248644585584107402932807927461967944889578938288747879 : Int) * 10735344773395996617087199479371247068043128127617081621694429598876650732336139152003714505358080053021212261376379714556235 * 8215743245558189545588933544621358271351899437560428732666804688575379704276015897416315279813185191245106529207378716314382724033494352058646528 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G011082P00LogY * q11EdgeS002G011082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G011082P00LogY * q11EdgeS002G011082P00LogP6) / ((1 : Rat) - (q11EdgeS002G011082P00LogY ^ 2))))) = N3.frac (456935542609755096234524863887224007792359152874668904034389777002116791997374701408837430553248644585584107402932807927461967944889578938288747879) (3163061149539902975051739414679222934470481283460765062076719805101521186146266120505281382728076298629366013744840805781037348752895325542578913280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G011082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (3163061149539902975051739414679222934470481283460765062076719805101521186146266120505281382728076298629366013744840805781037348752895325542578913280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (301653017953863427643941823451921742865608337732388025481864910612251394858004200029876840851600293982445336698993759706596121669091732553728000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((456935542609755096234524863887224007792359152874668904034389777002116791997374701408837430553248644585584107402932807927461967944889578938288747879 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 3163061149539902975051739414679222934470481283460765062076719805101521186146266120505281382728076298629366013744840805781037348752895325542578913280) * (301653017953863427643941823451921742865608337732388025481864910612251394858004200029876840851600293982445336698993759706596121669091732553728000000000000000000000 : Int) = (461756646928245705953979232764600952845064245062664175559719761337551022290460585658311179635361691998843622956418703767525382922298672066276212643155831032697527 : Int) * 3163061149539902975051739414679222934470481283460765062076719805101521186146266120505281382728076298629366013744840805781037348752895325542578913280 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G011082P00LogY * q11EdgeS002G011082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G011082P00LogY * q11EdgeS002G011082P00LogP6) / ((1 : Rat) - (q11EdgeS002G011082P00LogY ^ 2))))) + ((q11EdgeS002G011082P00LogK : Rat) * L2.lo)) = N3.frac (461756646928245705953979232764600952845064245062664175559719761337551022290460585658311179635361691998843622956418703767525382922298672066276212643155831032697527) (301653017953863427643941823451921742865608337732388025481864910612251394858004200029876840851600293982445336698993759706596121669091732553728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (10735344773395996617087199479371247068043128127617081621694429598876650732336139152003714505358080053021212261376379714556235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (8215743245558189545588933544621358271351899437560428732666804688575379704276015897416315279813185191245106529207378716314382724033494352058646528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3163061149539902975051739414679222934470481283460765062076719805101521186146266120505281382728076298629366013744840805781037348752895325542578913280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1550826986018947556067573931544429383091412277442214186609444846376013134994328253759002670262957301667407567633296468936968 : Int) * 8215743245558189545588933544621358271351899437560428732666804688575379704276015897416315279813185191245106529207378716314382724033494352058646528 + (23521219957781907814034665804452900425639205815673568977292657604582249242284392222245141450433902529776932127234089788110749148441 : Int) * 10735344773395996617087199479371247068043128127617081621694429598876650732336139152003714505358080053021212261376379714556235) * (3163061149539902975051739414679222934470481283460765062076719805101521186146266120505281382728076298629366013744840805781037348752895325542578913280 : Int) = (456935542609773207573892355956240814485028581607996646222867845650229307343730229740753989535259773344500941507880736165199938194026424215133047449 : Int) * 10735344773395996617087199479371247068043128127617081621694429598876650732336139152003714505358080053021212261376379714556235 * 8215743245558189545588933544621358271351899437560428732666804688575379704276015897416315279813185191245106529207378716314382724033494352058646528 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G011082P00LogY * q11EdgeS002G011082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G011082P00LogY * q11EdgeS002G011082P00LogP6) / ((1 : Rat) - (q11EdgeS002G011082P00LogY ^ 2))))) = N3.frac (456935542609773207573892355956240814485028581607996646222867845650229307343730229740753989535259773344500941507880736165199938194026424215133047449) (3163061149539902975051739414679222934470481283460765062076719805101521186146266120505281382728076298629366013744840805781037348752895325542578913280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3163061149539902975051739414679222934470481283460765062076719805101521186146266120505281382728076298629366013744840805781037348752895325542578913280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1270392643472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3163061149539902975051739414679222934470481283460765062076719805101521186146266120505281382728076298629366013744840805781037348752895325542578913280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((456935542609773207573892355956240814485028581607996646222867845650229307343730229740753989535259773344500941507880736165199938194026424215133047449 : Int) * 1270392643472 + (1 : Int) * 3163061149539902975051739414679222934470481283460765062076719805101521186146266120505281382728076298629366013744840805781037348752895325542578913280) * (3163061149539902975051739414679222934470481283460765062076719805101521186146266120505281382728076298629366013744840805781037348752895325542578913280 : Int) = (456935542612263037128395454117937486938411479179195626812253111968940879182287908855357490571444874184736765120122843008671768954354853816939137689 : Int) * 3163061149539902975051739414679222934470481283460765062076719805101521186146266120505281382728076298629366013744840805781037348752895325542578913280 * 1270392643472 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G011082P00LogY * q11EdgeS002G011082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G011082P00LogY * q11EdgeS002G011082P00LogP6) / ((1 : Rat) - (q11EdgeS002G011082P00LogY ^ 2))))) + ((q11EdgeS002G011082P00LogUp - q11EdgeS002G011082P00LogDown) / q11EdgeS002G011082P00LogDown)) = N3.frac (456935542612263037128395454117937486938411479179195626812253111968940879182287908855357490571444874184736765120122843008671768954354853816939137689) (3163061149539902975051739414679222934470481283460765062076719805101521186146266120505281382728076298629366013744840805781037348752895325542578913280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G011082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3163061149539902975051739414679222934470481283460765062076719805101521186146266120505281382728076298629366013744840805781037348752895325542578913280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (301653017953863427643941823451921742865608337732388025481864910612251394858004200029876840851600293982445336698993759706596121669091732553728000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((456935542612263037128395454117937486938411479179195626812253111968940879182287908855357490571444874184736765120122843008671768954354853816939137689 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 3163061149539902975051739414679222934470481283460765062076719805101521186146266120505281382728076298629366013744840805781037348752895325542578913280) * (301653017953863427643941823451921742865608337732388025481864910612251394858004200029876840851600293982445336698993759706596121669091732553728000000000000000000000 : Int) = (461756646928484881836337470272401368370134035438744227806462419717462980728291190884515393959405801518817684968389813890059994913890598306263821028957698579836233 : Int) * 3163061149539902975051739414679222934470481283460765062076719805101521186146266120505281382728076298629366013744840805781037348752895325542578913280 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G011082P00LogY * q11EdgeS002G011082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G011082P00LogY * q11EdgeS002G011082P00LogP6) / ((1 : Rat) - (q11EdgeS002G011082P00LogY ^ 2))))) + ((q11EdgeS002G011082P00LogUp - q11EdgeS002G011082P00LogDown) / q11EdgeS002G011082P00LogDown)) + ((q11EdgeS002G011082P00LogK : Rat) * L2.hi)) = N3.frac (461756646928484881836337470272401368370134035438744227806462419717462980728291190884515393959405801518817684968389813890059994913890598306263821028957698579836233) (301653017953863427643941823451921742865608337732388025481864910612251394858004200029876840851600293982445336698993759706596121669091732553728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (301653017953863427643941823451921742865608337732388025481864910612251394858004200029876840851600293982445336698993759706596121669091732553728000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1683082125099 : Int) * 301653017953863427643941823451921742865608337732388025481864910612251394858004200029876840851600293982445336698993759706596121669091732553728000000000000000000000 ≤ (461756646928245705953979232764600952845064245062664175559719761337551022290460585658311179635361691998843622956418703767525382922298672066276212643155831032697527 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 147887889360134232920463456065283384105914104830753447737200669600508077787413072259236409254867894544139704926218477767848559534299483285507204387272992019709952 rfl
  have hInt114 : (461756646928245705953979232764600952845064245062664175559719761337551022290460585658311179635361691998843622956418703767525382922298672066276212643155831032697527 : Int) * 1099511627776 < ((1683082125099 : Int)+1) * 301653017953863427643941823451921742865608337732388025481864910612251394858004200029876840851600293982445336698993759706596121669091732553728000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153765128593729194723478367386638358759694232901634577744664241011743317070591127770640431596732399438305631772775281938747562134792249268220795612727007980290047 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G011082P00LogY * q11EdgeS002G011082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G011082P00LogY * q11EdgeS002G011082P00LogP6) / ((1 : Rat) - (q11EdgeS002G011082P00LogY ^ 2))))) + ((q11EdgeS002G011082P00LogK : Rat) * L2.lo))) = N3.frac (1683082125099) 1099511627776 := root129_rdn_cert (1683082125099 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (301653017953863427643941823451921742865608337732388025481864910612251394858004200029876840851600293982445336698993759706596121669091732553728000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1683082125101 : Int)-1) * 301653017953863427643941823451921742865608337732388025481864910612251394858004200029876840851600293982445336698993759706596121669091732553728000000000000000000000 < (461756646928484881836337470272401368370134035438744227806462419717462980728291190884515393959405801518817684968389813890059994913890598306263821028957698579836233 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109211535142737609040574003912028593647183226997511731329820200535443533344457253450273961934366508642815257341006767837060483533310269074018398162500037334007807 rfl
  have hInt118 : (461756646928484881836337470272401368370134035438744227806462419717462980728291190884515393959405801518817684968389813890059994913890598306263821028957698579836233 : Int) * 1099511627776 ≤ (1683082125101 : Int) * 301653017953863427643941823451921742865608337732388025481864910612251394858004200029876840851600293982445336698993759706596121669091732553728000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 192441482811125818603367819539893149218425110734876294152044710076807861513546946579602878917233785339630079357986991869535638135781463479709601837499962665992192 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G011082P00LogY * q11EdgeS002G011082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G011082P00LogY * q11EdgeS002G011082P00LogP6) / ((1 : Rat) - (q11EdgeS002G011082P00LogY ^ 2))))) + ((q11EdgeS002G011082P00LogUp - q11EdgeS002G011082P00LogDown) / q11EdgeS002G011082P00LogDown)) + ((q11EdgeS002G011082P00LogK : Rat) * L2.hi))) = N3.frac (1683082125101) 1099511627776 := root129_rup_cert (1683082125101 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G011082P00LogPositive.lo = N3.frac (1683082125099) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G011082P00LogPositive.hi = N3.frac (1683082125101) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1683082125099 : Int) * 1099511627776 = (1683082125099 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G011082P00LogY * q11EdgeS002G011082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G011082P00LogY * q11EdgeS002G011082P00LogP6) / ((1 : Rat) - (q11EdgeS002G011082P00LogY ^ 2))))) + ((q11EdgeS002G011082P00LogK : Rat) * L2.lo))) = q11EdgeS002G011082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1683082125101 : Int) * 1099511627776 = (1683082125101 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G011082P00LogY * q11EdgeS002G011082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G011082P00LogY * q11EdgeS002G011082P00LogP6) / ((1 : Rat) - (q11EdgeS002G011082P00LogY ^ 2))))) + ((q11EdgeS002G011082P00LogUp - q11EdgeS002G011082P00LogDown) / q11EdgeS002G011082P00LogDown)) + ((q11EdgeS002G011082P00LogK : Rat) * L2.hi))) = q11EdgeS002G011082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G011082P00LogValue : QI := ⟨((1683082125099 : Rat) / 1099511627776), ((1683082125101 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G011082P00LogValue_exact : logI q11EdgeS002G011082P00LogArgument = q11EdgeS002G011082P00LogValue := by
  refine q11LogI082_exact q11EdgeS002G011082P00LogArgument q11EdgeS002G011082P00LogK q11EdgeS002G011082P00LogPositive q11EdgeS002G011082P00LogValue q11EdgeS002G011082P00LogK_exact q11EdgeS002G011082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P00LogArgument = N3.frac (28487849622903670957934659957901682548721) (6163984432618298222817103491618025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6163984432618298222817103491618025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6163984432618298222817103491618024999999 rfl
  have hInt7 : (0 : Int) * 6163984432618298222817103491618025000000 < (28487849622903670957934659957901682548721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28487849622903670957934659957901682548720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G011082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G011082P00LogPositive.lo = N3.frac (1683082125099) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G011082P00LogPositive.hi = N3.frac (1683082125101) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G011082P00LogValue.lo = N3.frac (1683082125099) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G011082P00LogValue.hi = N3.frac (1683082125101) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1683082125099 : Int) * 1099511627776 = (1683082125099 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G011082P00LogPositive.lo = q11EdgeS002G011082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1683082125101 : Int) * 1099511627776 = (1683082125101 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G011082P00LogPositive.hi = q11EdgeS002G011082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G011082P00AtanMagnitude : Rat := ((56104751388325255437 : Rat) / 4192075431250000000)
def q11EdgeS002G011082P00AtanReduced : Rat := ((4192075431250000000 : Rat) / 56104751388325255437)
def q11EdgeS002G011082P00AtanRatio : Rat := ((4192075431250000000 : Rat) / 56104751388325255437)
def q11EdgeS002G011082P00AtanDown : Rat := ((82154105795 : Rat) / 1099511627776)
def q11EdgeS002G011082P00AtanUp : Rat := ((20538526449 : Rat) / 274877906944)
def q11EdgeS002G011082P00AtanIndex : Nat := 0
theorem q11EdgeS002G011082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G011082P00AtanArgument = q11EdgeS002G011082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G011082P00AtanArgument = N3.frac (56104751388325255437) (4192075431250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4192075431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4192075431249999999 rfl
  have hInt5 : (0 : Int) * 4192075431250000000 ≤ (56104751388325255437 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56104751388325255437 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G011082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G011082P00AtanMagnitude = N3.frac (56104751388325255437) (4192075431250000000) := rfl
  have hInt8 : (4192075431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4192075431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (56104751388325255437 : Int) * 4192075431250000000 = (56104751388325255437 : Int) * 4192075431250000000 := rfl
  have hBridge11 : q11EdgeS002G011082P00AtanArgument = q11EdgeS002G011082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G011082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G011082P00AtanMagnitude = q11EdgeS002G011082P00AtanReduced := by
  have hBridge1 : q11EdgeS002G011082P00AtanMagnitude = N3.frac (56104751388325255437) (4192075431250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4192075431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4192075431249999999 rfl
  have hInt5 : (1 : Int) * 4192075431250000000 < (56104751388325255437 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51912675957075255436 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G011082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4192075431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (56104751388325255437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (56104751388325255437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4192075431250000000 * (56104751388325255437 : Int) = (4192075431250000000 : Int) * 1 * (56104751388325255437 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G011082P00AtanMagnitude) = N3.frac (4192075431250000000) (56104751388325255437) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G011082P00AtanReduced = N3.frac (4192075431250000000) (56104751388325255437) := rfl
  have hInt14 : (56104751388325255437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (56104751388325255437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4192075431250000000 : Int) * 56104751388325255437 = (4192075431250000000 : Int) * 56104751388325255437 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G011082P00AtanMagnitude) = q11EdgeS002G011082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G011082P00AtanIndex_exact : atIdx q11EdgeS002G011082P00AtanReduced = q11EdgeS002G011082P00AtanIndex := by
  have hBridge1 : q11EdgeS002G011082P00AtanReduced = N3.frac (4192075431250000000) (56104751388325255437) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (56104751388325255437 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56104751388325255436 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (4192075431250000000 : Int) * 8 < (1 : Int) * 56104751388325255437 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22568147938325255436 rfl
  have hBridge13 : q11EdgeS002G011082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G011082P00AtanIndex]
theorem q11EdgeS002G011082P00AtanRatio_exact : (q11EdgeS002G011082P00AtanReduced - (q11EdgeS002G011082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G011082P00AtanReduced * ((q11EdgeS002G011082P00AtanIndex : Rat) / 4)) = q11EdgeS002G011082P00AtanRatio := by
  have hBridge1 : q11EdgeS002G011082P00AtanReduced = N3.frac (4192075431250000000) (56104751388325255437) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G011082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G011082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G011082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G011082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (56104751388325255437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (56104751388325255437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4192075431250000000 : Int) * 1 - (0 : Int) * 56104751388325255437) * (56104751388325255437 : Int) = (4192075431250000000 : Int) * 56104751388325255437 * 1 := rfl
  have hBridge16 : (q11EdgeS002G011082P00AtanReduced - ((q11EdgeS002G011082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (4192075431250000000) (56104751388325255437) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (56104751388325255437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4192075431250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 56104751388325255437 * 1 := rfl
  have hBridge22 : (q11EdgeS002G011082P00AtanReduced * ((q11EdgeS002G011082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G011082P00AtanReduced * ((q11EdgeS002G011082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (56104751388325255437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56104751388325255437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (4192075431250000000 : Int) * 1 * (56104751388325255437 : Int) = (4192075431250000000 : Int) * 56104751388325255437 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G011082P00AtanReduced - ((q11EdgeS002G011082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G011082P00AtanReduced * ((q11EdgeS002G011082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4192075431250000000) (56104751388325255437) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G011082P00AtanRatio = N3.frac (4192075431250000000) (56104751388325255437) := rfl
  have hInt35 : (56104751388325255437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (56104751388325255437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (4192075431250000000 : Int) * 56104751388325255437 = (4192075431250000000 : Int) * 56104751388325255437 := rfl
  have hBridge38 : ((q11EdgeS002G011082P00AtanReduced - ((q11EdgeS002G011082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G011082P00AtanReduced * ((q11EdgeS002G011082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G011082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G011082P00AtanDown_exact : rdn q11EdgeS002G011082P00AtanRatio = q11EdgeS002G011082P00AtanDown := by
  have hBridge1 : q11EdgeS002G011082P00AtanRatio = N3.frac (4192075431250000000) (56104751388325255437) := rfl
  have hInt2 : 0 < (56104751388325255437 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (82154105795 : Int) * 56104751388325255437 ≤ (4192075431250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14818515358303042585 rfl
  have hInt4 : (4192075431250000000 : Int) * 1099511627776 < ((82154105795 : Int)+1) * 56104751388325255437 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41286236030022212851 rfl
  have hBridge5 : (rdn q11EdgeS002G011082P00AtanRatio) = N3.frac (82154105795) 1099511627776 := root129_rdn_cert (82154105795 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G011082P00AtanDown = N3.frac (82154105795) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (82154105795 : Int) * 1099511627776 = (82154105795 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G011082P00AtanRatio) = q11EdgeS002G011082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G011082P00AtanUp_exact : rup q11EdgeS002G011082P00AtanRatio = q11EdgeS002G011082P00AtanUp := by
  have hBridge1 : q11EdgeS002G011082P00AtanRatio = N3.frac (4192075431250000000) (56104751388325255437) := rfl
  have hInt2 : 0 < (56104751388325255437 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((82154105796 : Int)-1) * 56104751388325255437 < (4192075431250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14818515358303042584 rfl
  have hInt4 : (4192075431250000000 : Int) * 1099511627776 ≤ (82154105796 : Int) * 56104751388325255437 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41286236030022212852 rfl
  have hBridge5 : (rup q11EdgeS002G011082P00AtanRatio) = N3.frac (82154105796) 1099511627776 := root129_rup_cert (82154105796 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G011082P00AtanUp = N3.frac (20538526449) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (82154105796 : Int) * 274877906944 = (20538526449 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G011082P00AtanRatio) = q11EdgeS002G011082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G011082P00AtanH0 : Rat := ((1786180085505933998361056587695752018968817861836578412762849735026526180464812389493584598856299789538961716118081943362793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS002G011082P00AtanH1 : Rat := ((491766766171428070778295987537292093242919416300839965923183062288568075730758875655978424605279391 : Rat) / (693 * 2 ^ 320))
def q11EdgeS002G011082P00AtanH2 : Rat := ((1219563387239177848044433273005442374805628693621887732020042485012351264893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G011082P00AtanH3 : Rat := ((144063258171878620158614729487393682784381982441199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G011082P00AtanH4 : Rat := ((13237440341870136448529711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G011082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G011082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G011082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G011082P00AtanP1 : Rat := ((6749297098976052582025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G011082P00AtanP2 : Rat := ((45553011330246559323666157569777669353100625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G011082P00AtanP3 : Rat := ((307450807220856356795606074214247847055177578891766826470891265625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G011082P00AtanP4 : Rat := ((2075076841253571408229024017327381588293848263250371266514853149547513194566301375390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G011082P00AtanP5 : Rat := ((14005310104825120296501754530274652494468429993394726948280369729858882656832600955491548586410578324228515625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G011082P00AtanP6 : Rat := ((94525998860756179304555573479572836308091551206670707885431972440992504173733217656774088208590926621049007396796896541914306640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G011082P00AtanH6_exact : hsum (-q11EdgeS002G011082P00AtanDown ^ 2) 6 0 = q11EdgeS002G011082P00AtanH6 := by
  have hBridge1 : q11EdgeS002G011082P00AtanDown = N3.frac (82154105795) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82154105795 : Int) * (82154105795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6749297098976052582025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082P00AtanDown * q11EdgeS002G011082P00AtanDown) = N3.frac (6749297098976052582025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P00AtanDown ^ 2) = (q11EdgeS002G011082P00AtanDown * q11EdgeS002G011082P00AtanDown) := pow_two q11EdgeS002G011082P00AtanDown
  have hBridge8 : (q11EdgeS002G011082P00AtanDown ^ 2) = N3.frac (6749297098976052582025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P00AtanDown ^ 2)) = N3.frac (-6749297098976052582025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6749297098976052582025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G011082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G011082P00AtanH5_exact : hsum (-q11EdgeS002G011082P00AtanDown ^ 2) 5 1 = q11EdgeS002G011082P00AtanH5 := by
  have hBridge1 : q11EdgeS002G011082P00AtanDown = N3.frac (82154105795) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82154105795 : Int) * (82154105795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6749297098976052582025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082P00AtanDown * q11EdgeS002G011082P00AtanDown) = N3.frac (6749297098976052582025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P00AtanDown ^ 2) = (q11EdgeS002G011082P00AtanDown * q11EdgeS002G011082P00AtanDown) := pow_two q11EdgeS002G011082P00AtanDown
  have hBridge8 : (q11EdgeS002G011082P00AtanDown ^ 2) = N3.frac (6749297098976052582025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P00AtanDown ^ 2)) = N3.frac (-6749297098976052582025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6749297098976052582025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6749297098976052582025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G011082P00AtanDown ^ 2)) * q11EdgeS002G011082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G011082P00AtanDown ^ 2)) * q11EdgeS002G011082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G011082P00AtanDown ^ 2)) * q11EdgeS002G011082P00AtanH6)) = q11EdgeS002G011082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082P00AtanDown ^ 2) 5 0 q11EdgeS002G011082P00AtanH6 q11EdgeS002G011082P00AtanH5 q11EdgeS002G011082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_33eee47a86f7e1bd : q11EdgeS002G011082P00AtanH4 = N3.frac (13237440341870136448529711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G011082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P00AtanH4_exact : hsum (-q11EdgeS002G011082P00AtanDown ^ 2) 4 2 = q11EdgeS002G011082P00AtanH4 := by
  have hBridge1 : q11EdgeS002G011082P00AtanDown = N3.frac (82154105795) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82154105795 : Int) * (82154105795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6749297098976052582025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082P00AtanDown * q11EdgeS002G011082P00AtanDown) = N3.frac (6749297098976052582025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P00AtanDown ^ 2) = (q11EdgeS002G011082P00AtanDown * q11EdgeS002G011082P00AtanDown) := pow_two q11EdgeS002G011082P00AtanDown
  have hBridge8 : (q11EdgeS002G011082P00AtanDown ^ 2) = N3.frac (6749297098976052582025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P00AtanDown ^ 2)) = N3.frac (-6749297098976052582025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6749297098976052582025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P00AtanH4 = N3.frac (13237440341870136448529711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_33eee47a86f7e1bd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6749297098976052582025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6749297098976052582025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G011082P00AtanDown ^ 2)) * q11EdgeS002G011082P00AtanH5) = N3.frac (-6749297098976052582025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6749297098976052582025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13237440341870136448529711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G011082P00AtanDown ^ 2)) * q11EdgeS002G011082P00AtanH5)) = N3.frac (13237440341870136448529711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13237440341870136448529711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13237440341870136448529711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G011082P00AtanDown ^ 2)) * q11EdgeS002G011082P00AtanH5)) = q11EdgeS002G011082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082P00AtanDown ^ 2) 4 1 q11EdgeS002G011082P00AtanH5 q11EdgeS002G011082P00AtanH4 q11EdgeS002G011082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_38fba74b976ec246 : q11EdgeS002G011082P00AtanH3 = N3.frac (144063258171878620158614729487393682784381982441199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G011082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P00AtanH3_exact : hsum (-q11EdgeS002G011082P00AtanDown ^ 2) 3 3 = q11EdgeS002G011082P00AtanH3 := by
  have hBridge1 : q11EdgeS002G011082P00AtanDown = N3.frac (82154105795) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82154105795 : Int) * (82154105795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6749297098976052582025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082P00AtanDown * q11EdgeS002G011082P00AtanDown) = N3.frac (6749297098976052582025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P00AtanDown ^ 2) = (q11EdgeS002G011082P00AtanDown * q11EdgeS002G011082P00AtanDown) := pow_two q11EdgeS002G011082P00AtanDown
  have hBridge8 : (q11EdgeS002G011082P00AtanDown ^ 2) = N3.frac (6749297098976052582025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P00AtanDown ^ 2)) = N3.frac (-6749297098976052582025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6749297098976052582025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P00AtanH3 = N3.frac (144063258171878620158614729487393682784381982441199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_38fba74b976ec246
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082P00AtanH4 = N3.frac (13237440341870136448529711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_33eee47a86f7e1bd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6749297098976052582025 : Int) * (13237440341870136448529711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-89343417697252677650009850216905165936477044775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082P00AtanDown ^ 2)) * q11EdgeS002G011082P00AtanH4) = N3.frac (-89343417697252677650009850216905165936477044775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-89343417697252677650009850216905165936477044775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144063258171878620158614729487393682784381982441199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G011082P00AtanDown ^ 2)) * q11EdgeS002G011082P00AtanH4)) = N3.frac (144063258171878620158614729487393682784381982441199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144063258171878620158614729487393682784381982441199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144063258171878620158614729487393682784381982441199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G011082P00AtanDown ^ 2)) * q11EdgeS002G011082P00AtanH4)) = q11EdgeS002G011082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082P00AtanDown ^ 2) 3 2 q11EdgeS002G011082P00AtanH4 q11EdgeS002G011082P00AtanH3 q11EdgeS002G011082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a7810ad032d961a1 : q11EdgeS002G011082P00AtanH2 = N3.frac (1219563387239177848044433273005442374805628693621887732020042485012351264893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G011082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P00AtanH2_exact : hsum (-q11EdgeS002G011082P00AtanDown ^ 2) 2 4 = q11EdgeS002G011082P00AtanH2 := by
  have hBridge1 : q11EdgeS002G011082P00AtanDown = N3.frac (82154105795) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82154105795 : Int) * (82154105795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6749297098976052582025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082P00AtanDown * q11EdgeS002G011082P00AtanDown) = N3.frac (6749297098976052582025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P00AtanDown ^ 2) = (q11EdgeS002G011082P00AtanDown * q11EdgeS002G011082P00AtanDown) := pow_two q11EdgeS002G011082P00AtanDown
  have hBridge8 : (q11EdgeS002G011082P00AtanDown ^ 2) = N3.frac (6749297098976052582025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P00AtanDown ^ 2)) = N3.frac (-6749297098976052582025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6749297098976052582025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P00AtanH2 = N3.frac (1219563387239177848044433273005442374805628693621887732020042485012351264893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a7810ad032d961a1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082P00AtanH3 = N3.frac (144063258171878620158614729487393682784381982441199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_38fba74b976ec246
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6749297098976052582025 : Int) * (144063258171878620158614729487393682784381982441199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-972325730448498471358379001880031332563529382583241191646122496686847975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082P00AtanDown ^ 2)) * q11EdgeS002G011082P00AtanH3) = N3.frac (-972325730448498471358379001880031332563529382583241191646122496686847975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-972325730448498471358379001880031332563529382583241191646122496686847975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1219563387239177848044433273005442374805628693621887732020042485012351264893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G011082P00AtanDown ^ 2)) * q11EdgeS002G011082P00AtanH3)) = N3.frac (1219563387239177848044433273005442374805628693621887732020042485012351264893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1219563387239177848044433273005442374805628693621887732020042485012351264893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1219563387239177848044433273005442374805628693621887732020042485012351264893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G011082P00AtanDown ^ 2)) * q11EdgeS002G011082P00AtanH3)) = q11EdgeS002G011082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082P00AtanDown ^ 2) 2 3 q11EdgeS002G011082P00AtanH3 q11EdgeS002G011082P00AtanH2 q11EdgeS002G011082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_79cb068749ef65ca : q11EdgeS002G011082P00AtanH1 = N3.frac (491766766171428070778295987537292093242919416300839965923183062288568075730758875655978424605279391) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G011082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P00AtanH1_exact : hsum (-q11EdgeS002G011082P00AtanDown ^ 2) 1 5 = q11EdgeS002G011082P00AtanH1 := by
  have hBridge1 : q11EdgeS002G011082P00AtanDown = N3.frac (82154105795) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82154105795 : Int) * (82154105795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6749297098976052582025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082P00AtanDown * q11EdgeS002G011082P00AtanDown) = N3.frac (6749297098976052582025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P00AtanDown ^ 2) = (q11EdgeS002G011082P00AtanDown * q11EdgeS002G011082P00AtanDown) := pow_two q11EdgeS002G011082P00AtanDown
  have hBridge8 : (q11EdgeS002G011082P00AtanDown ^ 2) = N3.frac (6749297098976052582025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P00AtanDown ^ 2)) = N3.frac (-6749297098976052582025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6749297098976052582025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P00AtanH1 = N3.frac (491766766171428070778295987537292093242919416300839965923183062288568075730758875655978424605279391) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_79cb068749ef65ca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082P00AtanH2 = N3.frac (1219563387239177848044433273005442374805628693621887732020042485012351264893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a7810ad032d961a1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6749297098976052582025 : Int) * (1219563387239177848044433273005442374805628693621887732020042485012351264893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-1646239126302158254954026587874445230305328363546823934583549118364680924569091399325817477069665 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082P00AtanDown ^ 2)) * q11EdgeS002G011082P00AtanH2) = N3.frac (-1646239126302158254954026587874445230305328363546823934583549118364680924569091399325817477069665) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-1646239126302158254954026587874445230305328363546823934583549118364680924569091399325817477069665 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (491766766171428070778295987537292093242919416300839965923183062288568075730758875655978424605279391 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G011082P00AtanDown ^ 2)) * q11EdgeS002G011082P00AtanH2)) = N3.frac (491766766171428070778295987537292093242919416300839965923183062288568075730758875655978424605279391) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (491766766171428070778295987537292093242919416300839965923183062288568075730758875655978424605279391 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (491766766171428070778295987537292093242919416300839965923183062288568075730758875655978424605279391 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G011082P00AtanDown ^ 2)) * q11EdgeS002G011082P00AtanH2)) = q11EdgeS002G011082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082P00AtanDown ^ 2) 1 4 q11EdgeS002G011082P00AtanH2 q11EdgeS002G011082P00AtanH1 q11EdgeS002G011082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_468046945a1e92bd : q11EdgeS002G011082P00AtanH0 = N3.frac (1786180085505933998361056587695752018968817861836578412762849735026526180464812389493584598856299789538961716118081943362793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G011082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P00AtanH0_exact : hsum (-q11EdgeS002G011082P00AtanDown ^ 2) 0 6 = q11EdgeS002G011082P00AtanH0 := by
  have hBridge1 : q11EdgeS002G011082P00AtanDown = N3.frac (82154105795) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82154105795 : Int) * (82154105795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6749297098976052582025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082P00AtanDown * q11EdgeS002G011082P00AtanDown) = N3.frac (6749297098976052582025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P00AtanDown ^ 2) = (q11EdgeS002G011082P00AtanDown * q11EdgeS002G011082P00AtanDown) := pow_two q11EdgeS002G011082P00AtanDown
  have hBridge8 : (q11EdgeS002G011082P00AtanDown ^ 2) = N3.frac (6749297098976052582025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P00AtanDown ^ 2)) = N3.frac (-6749297098976052582025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6749297098976052582025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P00AtanH0 = N3.frac (1786180085505933998361056587695752018968817861836578412762849735026526180464812389493584598856299789538961716118081943362793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_468046945a1e92bd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082P00AtanH1 = N3.frac (491766766171428070778295987537292093242919416300839965923183062288568075730758875655978424605279391) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_79cb068749ef65ca
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6749297098976052582025 : Int) * (491766766171428070778295987537292093242919416300839965923183062288568075730758875655978424605279391 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-3319080008293654270495398502335209941668252594073481628797199056142621592858558384759630966835727646119182059032069546775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082P00AtanDown ^ 2)) * q11EdgeS002G011082P00AtanH1) = N3.frac (-3319080008293654270495398502335209941668252594073481628797199056142621592858558384759630966835727646119182059032069546775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-3319080008293654270495398502335209941668252594073481628797199056142621592858558384759630966835727646119182059032069546775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1786180085505933998361056587695752018968817861836578412762849735026526180464812389493584598856299789538961716118081943362793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G011082P00AtanDown ^ 2)) * q11EdgeS002G011082P00AtanH1)) = N3.frac (1786180085505933998361056587695752018968817861836578412762849735026526180464812389493584598856299789538961716118081943362793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1786180085505933998361056587695752018968817861836578412762849735026526180464812389493584598856299789538961716118081943362793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1786180085505933998361056587695752018968817861836578412762849735026526180464812389493584598856299789538961716118081943362793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G011082P00AtanDown ^ 2)) * q11EdgeS002G011082P00AtanH1)) = q11EdgeS002G011082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082P00AtanDown ^ 2) 0 5 q11EdgeS002G011082P00AtanH1 q11EdgeS002G011082P00AtanH0 q11EdgeS002G011082P00AtanH1_exact hBridge33
theorem q11EdgeS002G011082P00AtanP0_exact : (q11EdgeS002G011082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G011082P00AtanP0 := by
  have hBridge1 : q11EdgeS002G011082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G011082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bc21803e871b3d4f : q11EdgeS002G011082P00AtanP1 = N3.frac (6749297098976052582025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G011082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P00AtanP1_exact : (q11EdgeS002G011082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G011082P00AtanP1 := by
  have hBridge1 : q11EdgeS002G011082P00AtanP1 = N3.frac (6749297098976052582025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bc21803e871b3d4f
  have hBridge2 : q11EdgeS002G011082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G011082P00AtanDown = N3.frac (82154105795) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82154105795 : Int) * (82154105795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6749297098976052582025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G011082P00AtanDown * q11EdgeS002G011082P00AtanDown) = N3.frac (6749297098976052582025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P00AtanDown ^ 2) = (q11EdgeS002G011082P00AtanDown * q11EdgeS002G011082P00AtanDown) := pow_two q11EdgeS002G011082P00AtanDown
  have hBridge10 : (q11EdgeS002G011082P00AtanDown ^ 2) = N3.frac (6749297098976052582025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6749297098976052582025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6749297098976052582025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P00AtanP0 * (q11EdgeS002G011082P00AtanDown ^ 2)) = N3.frac (6749297098976052582025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6749297098976052582025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6749297098976052582025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082P00AtanP0 * (q11EdgeS002G011082P00AtanDown ^ 2)) = q11EdgeS002G011082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P00AtanDown ^ 2) 0 q11EdgeS002G011082P00AtanP0 q11EdgeS002G011082P00AtanP1 q11EdgeS002G011082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_769725a7b49b6e14 : q11EdgeS002G011082P00AtanP2 = N3.frac (45553011330246559323666157569777669353100625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G011082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P00AtanP2_exact : (q11EdgeS002G011082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G011082P00AtanP2 := by
  have hBridge1 : q11EdgeS002G011082P00AtanP2 = N3.frac (45553011330246559323666157569777669353100625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_769725a7b49b6e14
  have hBridge2 : q11EdgeS002G011082P00AtanP1 = N3.frac (6749297098976052582025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bc21803e871b3d4f
  have hBridge3 : q11EdgeS002G011082P00AtanDown = N3.frac (82154105795) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82154105795 : Int) * (82154105795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6749297098976052582025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G011082P00AtanDown * q11EdgeS002G011082P00AtanDown) = N3.frac (6749297098976052582025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P00AtanDown ^ 2) = (q11EdgeS002G011082P00AtanDown * q11EdgeS002G011082P00AtanDown) := pow_two q11EdgeS002G011082P00AtanDown
  have hBridge10 : (q11EdgeS002G011082P00AtanDown ^ 2) = N3.frac (6749297098976052582025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6749297098976052582025 : Int) * (6749297098976052582025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (45553011330246559323666157569777669353100625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P00AtanP1 * (q11EdgeS002G011082P00AtanDown ^ 2)) = N3.frac (45553011330246559323666157569777669353100625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45553011330246559323666157569777669353100625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (45553011330246559323666157569777669353100625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082P00AtanP1 * (q11EdgeS002G011082P00AtanDown ^ 2)) = q11EdgeS002G011082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P00AtanDown ^ 2) 1 q11EdgeS002G011082P00AtanP1 q11EdgeS002G011082P00AtanP2 q11EdgeS002G011082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_eac0fb7670855aab : q11EdgeS002G011082P00AtanP3 = N3.frac (307450807220856356795606074214247847055177578891766826470891265625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G011082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P00AtanP3_exact : (q11EdgeS002G011082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G011082P00AtanP3 := by
  have hBridge1 : q11EdgeS002G011082P00AtanP3 = N3.frac (307450807220856356795606074214247847055177578891766826470891265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_eac0fb7670855aab
  have hBridge2 : q11EdgeS002G011082P00AtanP2 = N3.frac (45553011330246559323666157569777669353100625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_769725a7b49b6e14
  have hBridge3 : q11EdgeS002G011082P00AtanDown = N3.frac (82154105795) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82154105795 : Int) * (82154105795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6749297098976052582025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G011082P00AtanDown * q11EdgeS002G011082P00AtanDown) = N3.frac (6749297098976052582025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P00AtanDown ^ 2) = (q11EdgeS002G011082P00AtanDown * q11EdgeS002G011082P00AtanDown) := pow_two q11EdgeS002G011082P00AtanDown
  have hBridge10 : (q11EdgeS002G011082P00AtanDown ^ 2) = N3.frac (6749297098976052582025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (45553011330246559323666157569777669353100625 : Int) * (6749297098976052582025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (307450807220856356795606074214247847055177578891766826470891265625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P00AtanP2 * (q11EdgeS002G011082P00AtanDown ^ 2)) = N3.frac (307450807220856356795606074214247847055177578891766826470891265625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (307450807220856356795606074214247847055177578891766826470891265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (307450807220856356795606074214247847055177578891766826470891265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082P00AtanP2 * (q11EdgeS002G011082P00AtanDown ^ 2)) = q11EdgeS002G011082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P00AtanDown ^ 2) 2 q11EdgeS002G011082P00AtanP2 q11EdgeS002G011082P00AtanP3 q11EdgeS002G011082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_df282af8da9311dd : q11EdgeS002G011082P00AtanP4 = N3.frac (2075076841253571408229024017327381588293848263250371266514853149547513194566301375390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G011082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P00AtanP4_exact : (q11EdgeS002G011082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G011082P00AtanP4 := by
  have hBridge1 : q11EdgeS002G011082P00AtanP4 = N3.frac (2075076841253571408229024017327381588293848263250371266514853149547513194566301375390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_df282af8da9311dd
  have hBridge2 : q11EdgeS002G011082P00AtanP3 = N3.frac (307450807220856356795606074214247847055177578891766826470891265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_eac0fb7670855aab
  have hBridge3 : q11EdgeS002G011082P00AtanDown = N3.frac (82154105795) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82154105795 : Int) * (82154105795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6749297098976052582025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G011082P00AtanDown * q11EdgeS002G011082P00AtanDown) = N3.frac (6749297098976052582025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P00AtanDown ^ 2) = (q11EdgeS002G011082P00AtanDown * q11EdgeS002G011082P00AtanDown) := pow_two q11EdgeS002G011082P00AtanDown
  have hBridge10 : (q11EdgeS002G011082P00AtanDown ^ 2) = N3.frac (6749297098976052582025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (307450807220856356795606074214247847055177578891766826470891265625 : Int) * (6749297098976052582025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2075076841253571408229024017327381588293848263250371266514853149547513194566301375390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P00AtanP3 * (q11EdgeS002G011082P00AtanDown ^ 2)) = N3.frac (2075076841253571408229024017327381588293848263250371266514853149547513194566301375390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2075076841253571408229024017327381588293848263250371266514853149547513194566301375390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2075076841253571408229024017327381588293848263250371266514853149547513194566301375390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082P00AtanP3 * (q11EdgeS002G011082P00AtanDown ^ 2)) = q11EdgeS002G011082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P00AtanDown ^ 2) 3 q11EdgeS002G011082P00AtanP3 q11EdgeS002G011082P00AtanP4 q11EdgeS002G011082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_54893408f917dccb : q11EdgeS002G011082P00AtanP5 = N3.frac (14005310104825120296501754530274652494468429993394726948280369729858882656832600955491548586410578324228515625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G011082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P00AtanP5_exact : (q11EdgeS002G011082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G011082P00AtanP5 := by
  have hBridge1 : q11EdgeS002G011082P00AtanP5 = N3.frac (14005310104825120296501754530274652494468429993394726948280369729858882656832600955491548586410578324228515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_54893408f917dccb
  have hBridge2 : q11EdgeS002G011082P00AtanP4 = N3.frac (2075076841253571408229024017327381588293848263250371266514853149547513194566301375390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_df282af8da9311dd
  have hBridge3 : q11EdgeS002G011082P00AtanDown = N3.frac (82154105795) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82154105795 : Int) * (82154105795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6749297098976052582025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G011082P00AtanDown * q11EdgeS002G011082P00AtanDown) = N3.frac (6749297098976052582025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P00AtanDown ^ 2) = (q11EdgeS002G011082P00AtanDown * q11EdgeS002G011082P00AtanDown) := pow_two q11EdgeS002G011082P00AtanDown
  have hBridge10 : (q11EdgeS002G011082P00AtanDown ^ 2) = N3.frac (6749297098976052582025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2075076841253571408229024017327381588293848263250371266514853149547513194566301375390625 : Int) * (6749297098976052582025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (14005310104825120296501754530274652494468429993394726948280369729858882656832600955491548586410578324228515625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P00AtanP4 * (q11EdgeS002G011082P00AtanDown ^ 2)) = N3.frac (14005310104825120296501754530274652494468429993394726948280369729858882656832600955491548586410578324228515625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14005310104825120296501754530274652494468429993394726948280369729858882656832600955491548586410578324228515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (14005310104825120296501754530274652494468429993394726948280369729858882656832600955491548586410578324228515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082P00AtanP4 * (q11EdgeS002G011082P00AtanDown ^ 2)) = q11EdgeS002G011082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P00AtanDown ^ 2) 4 q11EdgeS002G011082P00AtanP4 q11EdgeS002G011082P00AtanP5 q11EdgeS002G011082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f474f12b986353a2 : q11EdgeS002G011082P00AtanP6 = N3.frac (94525998860756179304555573479572836308091551206670707885431972440992504173733217656774088208590926621049007396796896541914306640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G011082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P00AtanP6_exact : (q11EdgeS002G011082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G011082P00AtanP6 := by
  have hBridge1 : q11EdgeS002G011082P00AtanP6 = N3.frac (94525998860756179304555573479572836308091551206670707885431972440992504173733217656774088208590926621049007396796896541914306640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f474f12b986353a2
  have hBridge2 : q11EdgeS002G011082P00AtanP5 = N3.frac (14005310104825120296501754530274652494468429993394726948280369729858882656832600955491548586410578324228515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_54893408f917dccb
  have hBridge3 : q11EdgeS002G011082P00AtanDown = N3.frac (82154105795) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82154105795 : Int) * (82154105795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6749297098976052582025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G011082P00AtanDown * q11EdgeS002G011082P00AtanDown) = N3.frac (6749297098976052582025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P00AtanDown ^ 2) = (q11EdgeS002G011082P00AtanDown * q11EdgeS002G011082P00AtanDown) := pow_two q11EdgeS002G011082P00AtanDown
  have hBridge10 : (q11EdgeS002G011082P00AtanDown ^ 2) = N3.frac (6749297098976052582025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14005310104825120296501754530274652494468429993394726948280369729858882656832600955491548586410578324228515625 : Int) * (6749297098976052582025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (94525998860756179304555573479572836308091551206670707885431972440992504173733217656774088208590926621049007396796896541914306640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P00AtanP5 * (q11EdgeS002G011082P00AtanDown ^ 2)) = N3.frac (94525998860756179304555573479572836308091551206670707885431972440992504173733217656774088208590926621049007396796896541914306640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (94525998860756179304555573479572836308091551206670707885431972440992504173733217656774088208590926621049007396796896541914306640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (94525998860756179304555573479572836308091551206670707885431972440992504173733217656774088208590926621049007396796896541914306640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082P00AtanP5 * (q11EdgeS002G011082P00AtanDown ^ 2)) = q11EdgeS002G011082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P00AtanDown ^ 2) 5 q11EdgeS002G011082P00AtanP5 q11EdgeS002G011082P00AtanP6 q11EdgeS002G011082P00AtanP5_exact hBridge19
def q11EdgeS002G011082P00AtanSeries : QI := ⟨((2306202939632122229136001872563087361811694160130391624139162730980855315354706642969914779446182124140054853626731305484857322491229738744701961647442223845905 : Rat) / (9009 * 2 ^ 520)), ((2306202939660256825084488994048706976271980004823049476760761612659495511788110042217041657446789305629845221886954901107780267635933557644869684886297353760239 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS002G011082P00AtanShifted : QI := ⟨((2306202939632122229136001872563087361811694160130391624139162730980855315354706642969914779446182124140054853626731305484857322491229738744701961647442223845905 : Rat) / (9009 * 2 ^ 520)), ((2306202939660256825084488994048706976271980004823049476760761612659495511788110042217041657446789305629845221886954901107780267635933557644869684886297353760239 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS002G011082P00AtanPositive : QI := ⟨((4412337944494641421566217623693129456374596965768806282803222357681907358011688747210922386454002843219293790541467162279207301332843258447869186852092641218200558317767093057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4412337944497324545736816562328565635704084356805790586407114659072185010038484153791526298268566679309736516463767616021940217336835190985454331201532142792202127927617655999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G011082P00AtanValue : QI := ⟨((1645107096005 : Rat) / 1099511627776), ((1645107096007 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_eed9aa77e5d23dd7 : q11EdgeS002G011082P00AtanSeries.lo = N3.frac (2306202939632122229136001872563087361811694160130391624139162730980855315354706642969914779446182124140054853626731305484857322491229738744701961647442223845905) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G011082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3b4ac6045c53ad78 : q11EdgeS002G011082P00AtanSeries.hi = N3.frac (2306202939660256825084488994048706976271980004823049476760761612659495511788110042217041657446789305629845221886954901107780267635933557644869684886297353760239) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G011082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P00AtanSeries_exact : atser q11EdgeS002G011082P00AtanRatio = q11EdgeS002G011082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G011082P00AtanRatio q11EdgeS002G011082P00AtanDown q11EdgeS002G011082P00AtanUp q11EdgeS002G011082P00AtanH0 q11EdgeS002G011082P00AtanP6 q11EdgeS002G011082P00AtanSeries
    q11EdgeS002G011082P00AtanDown_exact q11EdgeS002G011082P00AtanUp_exact q11EdgeS002G011082P00AtanH0_exact q11EdgeS002G011082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P00AtanDown = N3.frac (82154105795) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G011082P00AtanUp = N3.frac (20538526449) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G011082P00AtanH0 = N3.frac (1786180085505933998361056587695752018968817861836578412762849735026526180464812389493584598856299789538961716118081943362793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_468046945a1e92bd
  have hBridge7 : q11EdgeS002G011082P00AtanP6 = N3.frac (94525998860756179304555573479572836308091551206670707885431972440992504173733217656774088208590926621049007396796896541914306640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f474f12b986353a2
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (82154105795 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82154105795 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G011082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (82154105795 : Int) * (1786180085505933998361056587695752018968817861836578412762849735026526180464812389493584598856299789538961716118081943362793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (146742027713576647801641599513538506638449109427407955922932335377056948961243459321282695608223088912020095100419660687506094188685435 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G011082P00AtanDown * q11EdgeS002G011082P00AtanH0) = N3.frac (146742027713576647801641599513538506638449109427407955922932335377056948961243459321282695608223088912020095100419660687506094188685435) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (82154105795 : Int) * (94525998860756179304555573479572836308091551206670707885431972440992504173733217656774088208590926621049007396796896541914306640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (7765698910784612628286448109097723065463170512378485245347319003192822582690857823480380441103241013502742027556189782632097599577977294921875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G011082P00AtanDown * q11EdgeS002G011082P00AtanP6) = N3.frac (7765698910784612628286448109097723065463170512378485245347319003192822582690857823480380441103241013502742027556189782632097599577977294921875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (7765698910784612628286448109097723065463170512378485245347319003192822582690857823480380441103241013502742027556189782632097599577977294921875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (7765698910784612628286448109097723065463170512378485245347319003192822582690857823480380441103241013502742027556189782632097599577977294921875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G011082P00AtanDown * q11EdgeS002G011082P00AtanP6) / (13 : Rat)) = N3.frac (7765698910784612628286448109097723065463170512378485245347319003192822582690857823480380441103241013502742027556189782632097599577977294921875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((146742027713576647801641599513538506638449109427407955922932335377056948961243459321282695608223088912020095100419660687506094188685435 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (7765698910784612628286448109097723065463170512378485245347319003192822582690857823480380441103241013502742027556189782632097599577977294921875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2306202939632122229136001872563087361811694160130391624139162730980855315354706642969914779446182124140054853626731305484857322491229738744701961647442223845905 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G011082P00AtanDown * q11EdgeS002G011082P00AtanH0) - ((q11EdgeS002G011082P00AtanDown * q11EdgeS002G011082P00AtanP6) / (13 : Rat))) = N3.frac (2306202939632122229136001872563087361811694160130391624139162730980855315354706642969914779446182124140054853626731305484857322491229738744701961647442223845905) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((146742027713576647801641599513538506638449109427407955922932335377056948961243459321282695608223088912020095100419660687506094188685435 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (7765698910784612628286448109097723065463170512378485245347319003192822582690857823480380441103241013502742027556189782632097599577977294921875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2306202939632132992394692220036190166828773369574560356093492887561405366738845068222014388975125467947346222718776020285307515370268466831974976723972985564655 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G011082P00AtanDown * q11EdgeS002G011082P00AtanH0) + ((q11EdgeS002G011082P00AtanDown * q11EdgeS002G011082P00AtanP6) / (13 : Rat))) = N3.frac (2306202939632132992394692220036190166828773369574560356093492887561405366738845068222014388975125467947346222718776020285307515370268466831974976723972985564655) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((20538526449 : Int) * 1099511627776 - (82154105795 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G011082P00AtanUp - q11EdgeS002G011082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((2306202939632132992394692220036190166828773369574560356093492887561405366738845068222014388975125467947346222718776020285307515370268466831974976723972985564655 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2306202939660256825084488994048706976271980004823049476760761612659495511788110042217041657446789305629845221886954901107780267635933557644869684886297353760239 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G011082P00AtanDown * q11EdgeS002G011082P00AtanH0) + ((q11EdgeS002G011082P00AtanDown * q11EdgeS002G011082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G011082P00AtanUp - q11EdgeS002G011082P00AtanDown)) = N3.frac (2306202939660256825084488994048706976271980004823049476760761612659495511788110042217041657446789305629845221886954901107780267635933557644869684886297353760239) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G011082P00AtanSeries.lo = N3.frac (2306202939632122229136001872563087361811694160130391624139162730980855315354706642969914779446182124140054853626731305484857322491229738744701961647442223845905) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eed9aa77e5d23dd7
  have hBridge52 : q11EdgeS002G011082P00AtanSeries.hi = N3.frac (2306202939660256825084488994048706976271980004823049476760761612659495511788110042217041657446789305629845221886954901107780267635933557644869684886297353760239) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3b4ac6045c53ad78
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (2306202939632122229136001872563087361811694160130391624139162730980855315354706642969914779446182124140054853626731305484857322491229738744701961647442223845905 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2306202939632122229136001872563087361811694160130391624139162730980855315354706642969914779446182124140054853626731305484857322491229738744701961647442223845905 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G011082P00AtanDown * q11EdgeS002G011082P00AtanH0) - ((q11EdgeS002G011082P00AtanDown * q11EdgeS002G011082P00AtanP6) / (13 : Rat))) = q11EdgeS002G011082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (2306202939660256825084488994048706976271980004823049476760761612659495511788110042217041657446789305629845221886954901107780267635933557644869684886297353760239 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2306202939660256825084488994048706976271980004823049476760761612659495511788110042217041657446789305629845221886954901107780267635933557644869684886297353760239 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G011082P00AtanDown * q11EdgeS002G011082P00AtanH0) + ((q11EdgeS002G011082P00AtanDown * q11EdgeS002G011082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G011082P00AtanUp - q11EdgeS002G011082P00AtanDown)) = q11EdgeS002G011082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2d93d2da52b21220 : q11EdgeS002G011082P00AtanShifted.lo = N3.frac (2306202939632122229136001872563087361811694160130391624139162730980855315354706642969914779446182124140054853626731305484857322491229738744701961647442223845905) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G011082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c4f974c5ec91ea46 : q11EdgeS002G011082P00AtanShifted.hi = N3.frac (2306202939660256825084488994048706976271980004823049476760761612659495511788110042217041657446789305629845221886954901107780267635933557644869684886297353760239) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G011082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P00AtanShifted_exact : atanS q11EdgeS002G011082P00AtanReduced = q11EdgeS002G011082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G011082P00AtanReduced q11EdgeS002G011082P00AtanRatio q11EdgeS002G011082P00AtanIndex q11EdgeS002G011082P00AtanSeries q11EdgeS002G011082P00AtanShifted
    q11EdgeS002G011082P00AtanIndex_exact q11EdgeS002G011082P00AtanRatio_exact q11EdgeS002G011082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P00AtanSeries.lo = N3.frac (2306202939632122229136001872563087361811694160130391624139162730980855315354706642969914779446182124140054853626731305484857322491229738744701961647442223845905) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eed9aa77e5d23dd7
  have hBridge5 : q11EdgeS002G011082P00AtanSeries.hi = N3.frac (2306202939660256825084488994048706976271980004823049476760761612659495511788110042217041657446789305629845221886954901107780267635933557644869684886297353760239) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3b4ac6045c53ad78
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2306202939632122229136001872563087361811694160130391624139162730980855315354706642969914779446182124140054853626731305484857322491229738744701961647442223845905 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2306202939632122229136001872563087361811694160130391624139162730980855315354706642969914779446182124140054853626731305484857322491229738744701961647442223845905 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G011082P00AtanSeries.lo) = N3.frac (2306202939632122229136001872563087361811694160130391624139162730980855315354706642969914779446182124140054853626731305484857322491229738744701961647442223845905) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2306202939660256825084488994048706976271980004823049476760761612659495511788110042217041657446789305629845221886954901107780267635933557644869684886297353760239 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2306202939660256825084488994048706976271980004823049476760761612659495511788110042217041657446789305629845221886954901107780267635933557644869684886297353760239 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G011082P00AtanSeries.hi) = N3.frac (2306202939660256825084488994048706976271980004823049476760761612659495511788110042217041657446789305629845221886954901107780267635933557644869684886297353760239) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G011082P00AtanShifted.lo = N3.frac (2306202939632122229136001872563087361811694160130391624139162730980855315354706642969914779446182124140054853626731305484857322491229738744701961647442223845905) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d93d2da52b21220
  have hBridge17 : q11EdgeS002G011082P00AtanShifted.hi = N3.frac (2306202939660256825084488994048706976271980004823049476760761612659495511788110042217041657446789305629845221886954901107780267635933557644869684886297353760239) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c4f974c5ec91ea46
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (2306202939632122229136001872563087361811694160130391624139162730980855315354706642969914779446182124140054853626731305484857322491229738744701961647442223845905 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2306202939632122229136001872563087361811694160130391624139162730980855315354706642969914779446182124140054853626731305484857322491229738744701961647442223845905 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G011082P00AtanSeries.lo) = q11EdgeS002G011082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (2306202939660256825084488994048706976271980004823049476760761612659495511788110042217041657446789305629845221886954901107780267635933557644869684886297353760239 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2306202939660256825084488994048706976271980004823049476760761612659495511788110042217041657446789305629845221886954901107780267635933557644869684886297353760239 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G011082P00AtanSeries.hi) = q11EdgeS002G011082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G011082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_88a5a4b19b835f81 : q11EdgeS002G011082P00AtanPositive.lo = N3.frac (4412337944494641421566217623693129456374596965768806282803222357681907358011688747210922386454002843219293790541467162279207301332843258447869186852092641218200558317767093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G011082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5deb68e623c76384 : q11EdgeS002G011082P00AtanPositive.hi = N3.frac (4412337944497324545736816562328565635704084356805790586407114659072185010038484153791526298268566679309736516463767616021940217336835190985454331201532142792202127927617655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G011082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P00AtanPositive_exact : atanP q11EdgeS002G011082P00AtanMagnitude = q11EdgeS002G011082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G011082P00AtanMagnitude q11EdgeS002G011082P00AtanReduced q11EdgeS002G011082P00AtanShifted q11EdgeS002G011082P00AtanPositive
    q11EdgeS002G011082P00AtanReduced_exact q11EdgeS002G011082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P00AtanMagnitude = N3.frac (56104751388325255437) (4192075431250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4192075431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4192075431249999999 rfl
  have hInt7 : (1 : Int) * 4192075431250000000 < (56104751388325255437 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51912675957075255436 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G011082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G011082P00AtanShifted.lo = N3.frac (2306202939632122229136001872563087361811694160130391624139162730980855315354706642969914779446182124140054853626731305484857322491229738744701961647442223845905) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d93d2da52b21220
  have hBridge24 : q11EdgeS002G011082P00AtanShifted.hi = N3.frac (2306202939660256825084488994048706976271980004823049476760761612659495511788110042217041657446789305629845221886954901107780267635933557644869684886297353760239) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c4f974c5ec91ea46
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (2306202939660256825084488994048706976271980004823049476760761612659495511788110042217041657446789305629845221886954901107780267635933557644869684886297353760239 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4412337944494641421566217623693129456374596965768806282803222357681907358011688747210922386454002843219293790541467162279207301332843258447869186852092641218200558317767093057 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G011082P00AtanShifted.hi) = N3.frac (4412337944494641421566217623693129456374596965768806282803222357681907358011688747210922386454002843219293790541467162279207301332843258447869186852092641218200558317767093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (2306202939632122229136001872563087361811694160130391624139162730980855315354706642969914779446182124140054853626731305484857322491229738744701961647442223845905 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4412337944497324545736816562328565635704084356805790586407114659072185010038484153791526298268566679309736516463767616021940217336835190985454331201532142792202127927617655999 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G011082P00AtanShifted.lo) = N3.frac (4412337944497324545736816562328565635704084356805790586407114659072185010038484153791526298268566679309736516463767616021940217336835190985454331201532142792202127927617655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G011082P00AtanPositive.lo = N3.frac (4412337944494641421566217623693129456374596965768806282803222357681907358011688747210922386454002843219293790541467162279207301332843258447869186852092641218200558317767093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_88a5a4b19b835f81
  have hBridge46 : q11EdgeS002G011082P00AtanPositive.hi = N3.frac (4412337944497324545736816562328565635704084356805790586407114659072185010038484153791526298268566679309736516463767616021940217336835190985454331201532142792202127927617655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5deb68e623c76384
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4412337944494641421566217623693129456374596965768806282803222357681907358011688747210922386454002843219293790541467162279207301332843258447869186852092641218200558317767093057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4412337944494641421566217623693129456374596965768806282803222357681907358011688747210922386454002843219293790541467162279207301332843258447869186852092641218200558317767093057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G011082P00AtanShifted.hi) = q11EdgeS002G011082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4412337944497324545736816562328565635704084356805790586407114659072185010038484153791526298268566679309736516463767616021940217336835190985454331201532142792202127927617655999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4412337944497324545736816562328565635704084356805790586407114659072185010038484153791526298268566679309736516463767616021940217336835190985454331201532142792202127927617655999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G011082P00AtanShifted.lo) = q11EdgeS002G011082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G011082P00AtanValue_exact : atanI q11EdgeS002G011082P00AtanArgument = q11EdgeS002G011082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G011082P00AtanArgument q11EdgeS002G011082P00AtanMagnitude q11EdgeS002G011082P00AtanPositive q11EdgeS002G011082P00AtanValue
    q11EdgeS002G011082P00AtanMagnitude_exact q11EdgeS002G011082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P00AtanArgument = N3.frac (56104751388325255437) (4192075431250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4192075431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4192075431249999999 rfl
  have hInt7 : (0 : Int) * 4192075431250000000 ≤ (56104751388325255437 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56104751388325255437 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G011082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G011082P00AtanPositive.lo = N3.frac (4412337944494641421566217623693129456374596965768806282803222357681907358011688747210922386454002843219293790541467162279207301332843258447869186852092641218200558317767093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_88a5a4b19b835f81
  have hBridge10 : q11EdgeS002G011082P00AtanPositive.hi = N3.frac (4412337944497324545736816562328565635704084356805790586407114659072185010038484153791526298268566679309736516463767616021940217336835190985454331201532142792202127927617655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5deb68e623c76384
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1645107096005 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4412337944494641421566217623693129456374596965768806282803222357681907358011688747210922386454002843219293790541467162279207301332843258447869186852092641218200558317767093057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2314452939927947098701476888343741990273072956857864744453576549832322108412225918526514311564919872312761493250526142063587932128389800145487505731216881600112748749737951232 rfl
  have hInt13 : (4412337944494641421566217623693129456374596965768806282803222357681907358011688747210922386454002843219293790541467162279207301332843258447869186852092641218200558317767093057 : Int) * 1099511627776 < ((1645107096005 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 634544658725687111993405709528242085958899862422332324391920643685484828768745387967823714611487182864472320479992725908615894293798350456256164774051956799887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G011082P00AtanPositive.lo) = N3.frac (1645107096005) 1099511627776 := root129_rdn_cert (1645107096005 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1645107096007 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4412337944497324545736816562328565635704084356805790586407114659072185010038484153791526298268566679309736516463767616021940217336835190985454331201532142792202127927617655999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2315581565614681827912964060798683468783144411255075106627048396891638229590803840376417568654050352462730472735667280455635164078422013391898764090527966905878453218101428223 rfl
  have hInt17 : (4412337944497324545736816562328565635704084356805790586407114659072185010038484153791526298268566679309736516463767616021940217336835190985454331201532142792202127927617655999 : Int) * 1099511627776 ≤ (1645107096007 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 633416033038952382781918537073300607448828408025121962218448796626168707590167466117920457522356702714503340994851587516568662343766137209844906414740871494121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G011082P00AtanPositive.hi) = N3.frac (1645107096007) 1099511627776 := root129_rup_cert (1645107096007 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G011082P00AtanValue.lo = N3.frac (1645107096005) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G011082P00AtanValue.hi = N3.frac (1645107096007) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1645107096005 : Int) * 1099511627776 = (1645107096005 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G011082P00AtanPositive.lo) = q11EdgeS002G011082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1645107096007 : Int) * 1099511627776 = (1645107096007 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G011082P00AtanPositive.hi) = q11EdgeS002G011082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G011082P00 : EV := ⟨⟨((-289524661313 : Rat) / 1099511627776), ((-289524661309 : Rat) / 1099511627776)⟩, ⟨((1683082125099 : Rat) / 2199023255552), ((1683082125101 : Rat) / 2199023255552)⟩, ⟨((1645107096005 : Rat) / 1099511627776), ((1645107096007 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G011082P00AtU_exact : edge q11EdgeS002G011082P00U q11EdgeS002G011082Y = q11EdgeS002G011082P00 := by
  refine q11Edge082_exact q11EdgeS002G011082P00U q11EdgeS002G011082Y q11EdgeS002G011082P00LogArgument q11EdgeS002G011082P00AtanArgument q11EdgeS002G011082P00LogValue q11EdgeS002G011082P00AtanValue q11EdgeS002G011082P00
    q11EdgeS002G011082P00LogArgument_exact q11EdgeS002G011082P00AtanArgument_exact q11EdgeS002G011082P00LogValue_exact q11EdgeS002G011082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P00U = N3.frac (168314254164975766311) (78511046564278445000) := rfl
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
  have hInt18 : (0 : Int) * 78511046564278445000 ≤ (168314254164975766311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168314254164975766311 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G011082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15702209312855689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15702209312855688 rfl
  have hInt22 : (0 : Int) * 15702209312855689 ≤ (2515245258750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2515245258750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G011082P00LogValue.lo = N3.frac (1683082125099) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G011082P00LogValue.hi = N3.frac (1683082125101) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1683082125099 : Int) * (2199023255552 : Int) = (1683082125099 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P00LogValue.lo) = N3.frac (1683082125099) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1683082125101 : Int) * (2199023255552 : Int) = (1683082125101 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P00LogValue.hi) = N3.frac (1683082125101) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G011082P00AtanValue.lo = N3.frac (1645107096005) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G011082P00AtanValue.hi = N3.frac (1645107096007) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1683082125099 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-515941130453 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P00LogValue.lo) - (1 : Rat)) = N3.frac (-515941130453) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172647617212574250553720176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (168314254164975766311 : Int) * (-515941130453 : Int) * (172647617212574250553720176640000 : Int) = (-86840246565231160429847293568883 : Int) * 78511046564278445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G011082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P00LogValue.lo) - (1 : Rat))) = N3.frac (-86840246565231160429847293568883) (172647617212574250553720176640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1079047607578589065960751104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2515245258750000 : Int) * (1645107096005 : Int) * (1079047607578589065960751104 : Int) = (258615488960159832268359375 : Int) * 15702209312855689 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G011082Y * q11EdgeS002G011082P00AtanValue.lo) = N3.frac (258615488960159832268359375) (1079047607578589065960751104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172647617212574250553720176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1079047607578589065960751104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172647617212574250553720176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-86840246565231160429847293568883 : Int) * 1079047607578589065960751104 + (258615488960159832268359375 : Int) * 172647617212574250553720176640000) * (172647617212574250553720176640000 : Int) = (-45461768331605587266909793568883 : Int) * 172647617212574250553720176640000 * 1079047607578589065960751104 := rfl
  have hBridge57 : ((q11EdgeS002G011082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082P00AtanValue.lo)) = N3.frac (-45461768331605587266909793568883) (172647617212574250553720176640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1683082125101 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-515941130451 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P00LogValue.hi) - (1 : Rat)) = N3.frac (-515941130451) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172647617212574250553720176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (168314254164975766311 : Int) * (-515941130451 : Int) * (172647617212574250553720176640000 : Int) = (-86840246564894531921517342036261 : Int) * 78511046564278445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G011082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P00LogValue.hi) - (1 : Rat))) = N3.frac (-86840246564894531921517342036261) (172647617212574250553720176640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1079047607578589065960751104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2515245258750000 : Int) * (1645107096007 : Int) * (1079047607578589065960751104 : Int) = (258615488960474237925703125 : Int) * 15702209312855689 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G011082Y * q11EdgeS002G011082P00AtanValue.hi) = N3.frac (258615488960474237925703125) (1079047607578589065960751104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172647617212574250553720176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1079047607578589065960751104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172647617212574250553720176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-86840246564894531921517342036261 : Int) * 1079047607578589065960751104 + (258615488960474237925703125 : Int) * 172647617212574250553720176640000) * (172647617212574250553720176640000 : Int) = (-45461768331218653853404842036261 : Int) * 172647617212574250553720176640000 * 1079047607578589065960751104 := rfl
  have hBridge77 : ((q11EdgeS002G011082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082P00AtanValue.hi)) = N3.frac (-45461768331218653853404842036261) (172647617212574250553720176640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172647617212574250553720176640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-289524661313 : Int) * 172647617212574250553720176640000 ≤ (-45461768331605587266909793568883 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 107962012974230745591850616225792 rfl
  have hInt80 : (-45461768331605587266909793568883 : Int) * 1099511627776 < ((-289524661313 : Int)+1) * 172647617212574250553720176640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64685604238343504961869560414207 rfl
  have hBridge81 : (rdn ((q11EdgeS002G011082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082P00AtanValue.lo))) = N3.frac (-289524661313) 1099511627776 := root129_rdn_cert (-289524661313 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172647617212574250553720176640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-289524661309 : Int)-1) * 172647617212574250553720176640000 < (-45461768331218653853404842036261 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15456948660261354999891271614463 rfl
  have hInt84 : (-45461768331218653853404842036261 : Int) * 1099511627776 ≤ (-289524661309 : Int) * 172647617212574250553720176640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 157190668552312895553828905025536 rfl
  have hBridge85 : (rup ((q11EdgeS002G011082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082P00AtanValue.hi))) = N3.frac (-289524661309) 1099511627776 := root129_rup_cert (-289524661309 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G011082P00.g.lo = N3.frac (-289524661313) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-289524661313 : Int) * 1099511627776 = (-289524661313 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G011082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082P00AtanValue.lo))) = q11EdgeS002G011082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G011082P00.g.hi = N3.frac (-289524661309) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-289524661309 : Int) * 1099511627776 = (-289524661309 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G011082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082P00AtanValue.hi))) = q11EdgeS002G011082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G011082P00.l.lo = N3.frac (1683082125099) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1683082125099 : Int) * 2199023255552 = (1683082125099 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P00LogValue.lo) = q11EdgeS002G011082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G011082P00.l.hi = N3.frac (1683082125101) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1683082125101 : Int) * 2199023255552 = (1683082125101 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P00LogValue.hi) = q11EdgeS002G011082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G011082P00.a.lo = N3.frac (1645107096005) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1645107096005 : Int) * 1099511627776 = (1645107096005 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G011082P00AtanValue.lo = q11EdgeS002G011082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G011082P00.a.hi = N3.frac (1645107096007) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1645107096007 : Int) * 1099511627776 = (1645107096007 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G011082P00AtanValue.hi = q11EdgeS002G011082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G011082P00_exact : edge (q11EdgeS002G011082X - pinnedEdge 0) q11EdgeS002G011082Y = q11EdgeS002G011082P00 := by
  rw [q11EdgeS002G011082P00U_exact]
  exact q11EdgeS002G011082P00AtU_exact

end Li2Lean.P0.Q11Data
end
