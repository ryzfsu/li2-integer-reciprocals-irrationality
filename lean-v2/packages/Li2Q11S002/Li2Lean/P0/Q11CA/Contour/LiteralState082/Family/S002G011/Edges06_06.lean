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
def q11EdgeS002G011082P06U : Rat := ((109430969241766932561 : Rat) / 78511046564278445000)
def q11EdgeS002G011082P06LogArgument : Rat := ((12133298496984149324356075397955122018721 : Rat) / 6163984432618298222817103491618025000000)
def q11EdgeS002G011082P06AtanArgument : Rat := ((36476989747255644187 : Rat) / 4192075431250000000)
theorem q11EdgeS002G011082P06U_exact : q11EdgeS002G011082X - pinnedEdge 6 = q11EdgeS002G011082P06U := by
  have hBridge1 : q11EdgeS002G011082X = N3.frac (187942015806045377561) (78511046564278445000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187942015806045377561 : Int) * 32 - (32 : Int) * 78511046564278445000) * (78511046564278445000 : Int) = (109430969241766932561 : Int) * 78511046564278445000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G011082X - pinnedEdge 6) = N3.frac (109430969241766932561) (78511046564278445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G011082P06U = N3.frac (109430969241766932561) (78511046564278445000) := rfl
  have hInt9 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (109430969241766932561 : Int) * 78511046564278445000 = (109430969241766932561 : Int) * 78511046564278445000 := rfl
  have hBridge12 : (q11EdgeS002G011082X - pinnedEdge 6) = q11EdgeS002G011082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G011082P06LogArgument_exact : q11EdgeS002G011082P06U ^ 2 + q11EdgeS002G011082Y ^ 2 = q11EdgeS002G011082P06LogArgument := by
  have hBridge1 : q11EdgeS002G011082P06U = N3.frac (109430969241766932561) (78511046564278445000) := rfl
  have hInt2 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (109430969241766932561 : Int) * (109430969241766932561 : Int) * (6163984432618298222817103491618025000000 : Int) = (11975137029192540463067012897955122018721 : Int) * 78511046564278445000 * 78511046564278445000 := rfl
  have hBridge6 : (q11EdgeS002G011082P06U * q11EdgeS002G011082P06U) = N3.frac (11975137029192540463067012897955122018721) (6163984432618298222817103491618025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P06U ^ 2) = (q11EdgeS002G011082P06U * q11EdgeS002G011082P06U) := pow_two q11EdgeS002G011082P06U
  have hBridge8 : (q11EdgeS002G011082P06U ^ 2) = N3.frac (11975137029192540463067012897955122018721) (6163984432618298222817103491618025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((11975137029192540463067012897955122018721 : Int) * 246559377304731928912684139664721 + (6326458711664354451562500000000 : Int) * 6163984432618298222817103491618025000000) * (6163984432618298222817103491618025000000 : Int) = (12133298496984149324356075397955122018721 : Int) * 6163984432618298222817103491618025000000 * 246559377304731928912684139664721 := rfl
  have hBridge21 : ((q11EdgeS002G011082P06U ^ 2) + (q11EdgeS002G011082Y ^ 2)) = N3.frac (12133298496984149324356075397955122018721) (6163984432618298222817103491618025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G011082P06LogArgument = N3.frac (12133298496984149324356075397955122018721) (6163984432618298222817103491618025000000) := rfl
  have hInt23 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12133298496984149324356075397955122018721 : Int) * 6163984432618298222817103491618025000000 = (12133298496984149324356075397955122018721 : Int) * 6163984432618298222817103491618025000000 := rfl
  have hBridge26 : ((q11EdgeS002G011082P06U ^ 2) + (q11EdgeS002G011082Y ^ 2)) = q11EdgeS002G011082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G011082P06AtanArgument_exact : q11EdgeS002G011082P06U / q11EdgeS002G011082Y = q11EdgeS002G011082P06AtanArgument := by
  have hBridge1 : q11EdgeS002G011082P06U = N3.frac (109430969241766932561) (78511046564278445000) := rfl
  have hBridge2 : q11EdgeS002G011082Y = N3.frac (2515245258750000) (15702209312855689) := rfl
  have hInt3 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4192075431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2515245258750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (109430969241766932561 : Int) * 15702209312855689 * (4192075431250000000 : Int) = (36476989747255644187 : Int) * 78511046564278445000 * (2515245258750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G011082P06U / q11EdgeS002G011082Y) = N3.frac (36476989747255644187) (4192075431250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G011082P06AtanArgument = N3.frac (36476989747255644187) (4192075431250000000) := rfl
  have hInt10 : (4192075431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4192075431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (36476989747255644187 : Int) * 4192075431250000000 = (36476989747255644187 : Int) * 4192075431250000000 := rfl
  have hBridge13 : (q11EdgeS002G011082P06U / q11EdgeS002G011082Y) = q11EdgeS002G011082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G011082P06LogK : Int := 1
def q11EdgeS002G011082P06LogDown : Rat := ((1082149292113 : Rat) / 1099511627776)
def q11EdgeS002G011082P06LogUp : Rat := ((541074646057 : Rat) / 549755813888)
def q11EdgeS002G011082P06LogY : Rat := ((-17362335663 : Rat) / 2181660919889)
theorem q11EdgeS002G011082P06LogK_exact : logRed q11EdgeS002G011082P06LogArgument = q11EdgeS002G011082P06LogK := by
  have hBridge1 : q11EdgeS002G011082P06LogArgument = N3.frac (12133298496984149324356075397955122018721) (6163984432618298222817103491618025000000) := rfl
  have hInt2 : (6163984432618298222817103491618025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2123949366900439356541046366568731931681 : Int) * 12133298496984149324356075397955122018721 + (-4180820367538939715104944194981499140663 : Int) * 6163984432618298222817103491618025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G011082P06LogArgument.num = (12133298496984149324356075397955122018721 : Int) ∧ q11EdgeS002G011082P06LogArgument.den = (6163984432618298222817103491618025000000 : Nat) := N3.canonical hInt2 (2123949366900439356541046366568731931681) (-4180820367538939715104944194981499140663) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 12133298496984149324356075397955122018721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (12133298496984149324356075397955122018721 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 12133298496984149324356075397955122018721 = 133 := N3.log2 hInt5 hInt6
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
  have hInt21 : (12133298496984149324356075397955122018721 : Int) * 1 * (12327968865236596445634206983236050000000 : Int) = (12133298496984149324356075397955122018721 : Int) * 6163984432618298222817103491618025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G011082P06LogArgument / pow2z (1 : Int)) = N3.frac (12133298496984149324356075397955122018721) (12327968865236596445634206983236050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12327968865236596445634206983236050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12327968865236596445634206983236049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (12133298496984149324356075397955122018721 : Int) * 3 ≤ (4 : Int) * 12327968865236596445634206983236050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12911979969993937809468601739078833943837 rfl
  have hBridge42 : (q11EdgeS002G011082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12327968865236596445634206983236050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12327968865236596445634206983236049999999 rfl
  have hInt45 : (2 : Int) * 12327968865236596445634206983236050000000 ≤ (12133298496984149324356075397955122018721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11743957760479255081799812227393266056163 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G011082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (133 : Int) - 132 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G011082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G011082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 12133298496984149324356075397955122018721 : Int) - (Nat.log2 6163984432618298222817103491618025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G011082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G011082P06LogDown_exact : rdn (q11EdgeS002G011082P06LogArgument / pow2z q11EdgeS002G011082P06LogK) = q11EdgeS002G011082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G011082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G011082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G011082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P06LogArgument = N3.frac (12133298496984149324356075397955122018721) (6163984432618298222817103491618025000000) := rfl
  have hInt10 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12327968865236596445634206983236050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12133298496984149324356075397955122018721 : Int) * 1 * (12327968865236596445634206983236050000000 : Int) = (12133298496984149324356075397955122018721 : Int) * 6163984432618298222817103491618025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P06LogArgument / pow2z q11EdgeS002G011082P06LogK) = N3.frac (12133298496984149324356075397955122018721) (12327968865236596445634206983236050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12327968865236596445634206983236050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1082149292113 : Int) * 12327968865236596445634206983236050000000 ≤ (12133298496984149324356075397955122018721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4249512588890087593610427118352205594496 rfl
  have hInt18 : (12133298496984149324356075397955122018721 : Int) * 1099511627776 < ((1082149292113 : Int)+1) * 12327968865236596445634206983236050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8078456276346508852023779864883844405503 rfl
  have hBridge19 : (rdn (q11EdgeS002G011082P06LogArgument / pow2z q11EdgeS002G011082P06LogK)) = N3.frac (1082149292113) 1099511627776 := root129_rdn_cert (1082149292113 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G011082P06LogDown = N3.frac (1082149292113) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1082149292113 : Int) * 1099511627776 = (1082149292113 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G011082P06LogArgument / pow2z q11EdgeS002G011082P06LogK)) = q11EdgeS002G011082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G011082P06LogUp_exact : rup (q11EdgeS002G011082P06LogArgument / pow2z q11EdgeS002G011082P06LogK) = q11EdgeS002G011082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G011082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G011082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G011082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P06LogArgument = N3.frac (12133298496984149324356075397955122018721) (6163984432618298222817103491618025000000) := rfl
  have hInt10 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12327968865236596445634206983236050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12133298496984149324356075397955122018721 : Int) * 1 * (12327968865236596445634206983236050000000 : Int) = (12133298496984149324356075397955122018721 : Int) * 6163984432618298222817103491618025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P06LogArgument / pow2z q11EdgeS002G011082P06LogK) = N3.frac (12133298496984149324356075397955122018721) (12327968865236596445634206983236050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12327968865236596445634206983236050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1082149292114 : Int)-1) * 12327968865236596445634206983236050000000 < (12133298496984149324356075397955122018721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4249512588890087593610427118352205594495 rfl
  have hInt18 : (12133298496984149324356075397955122018721 : Int) * 1099511627776 ≤ (1082149292114 : Int) * 12327968865236596445634206983236050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8078456276346508852023779864883844405504 rfl
  have hBridge19 : (rup (q11EdgeS002G011082P06LogArgument / pow2z q11EdgeS002G011082P06LogK)) = N3.frac (1082149292114) 1099511627776 := root129_rup_cert (1082149292114 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G011082P06LogUp = N3.frac (541074646057) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1082149292114 : Int) * 549755813888 = (541074646057 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G011082P06LogArgument / pow2z q11EdgeS002G011082P06LogK)) = q11EdgeS002G011082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G011082P06LogY_exact : logCoordinate q11EdgeS002G011082P06LogDown = q11EdgeS002G011082P06LogY := by
  have hBridge1 : q11EdgeS002G011082P06LogDown = N3.frac (1082149292113) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1082149292113 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-17362335663 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G011082P06LogDown - (1 : Rat)) = N3.frac (-17362335663) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1082149292113 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2181660919889 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G011082P06LogDown + (1 : Rat)) = N3.frac (2181660919889) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2181660919889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2181660919889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-17362335663 : Int) * 1099511627776 * (2181660919889 : Int) = (-17362335663 : Int) * 1099511627776 * (2181660919889 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G011082P06LogDown - (1 : Rat)) / (q11EdgeS002G011082P06LogDown + (1 : Rat))) = N3.frac (-17362335663) (2181660919889) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G011082P06LogDown = ((q11EdgeS002G011082P06LogDown - (1 : Rat)) / (q11EdgeS002G011082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G011082P06LogDown = N3.frac (-17362335663) (2181660919889) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G011082P06LogY = N3.frac (-17362335663) (2181660919889) := rfl
  have hInt23 : (2181660919889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2181660919889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-17362335663 : Int) * 2181660919889 = (-17362335663 : Int) * 2181660919889 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G011082P06LogDown = q11EdgeS002G011082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G011082P06LogH0 : Rat := ((940464529137902158518147406133140372811724864281042949797478667043681194161022578394233949110458455789910800605728930185237132 : Rat) / 940444674119568044947777749662564059455896221904641996377907999816534255693131884483280140751824603028238852226820762780756385)
def q11EdgeS002G011082P06LogH1 : Rat := ((197594681540370902975583204871863774623944064777646557863951446944595847054172602269829453265604787489 : Rat) / 592761518174434517343831321212892418148167590568743514386085593216837307518223653455714703294441111555)
def q11EdgeS002G011082P06LogH2 : Rat := ((8302977974508521184496518489553038070444295114779791752526491948192964786272 : Rat) / 41513011769601309038765199199368715319800534329494193817208529409292817381985)
def q11EdgeS002G011082P06LogH3 : Rat := ((249208635882907191903409143842375282584294228534775 : Rat) / 1744374518262089607342847141560835375660674888982157)
def q11EdgeS002G011082P06LogH4 : Rat := ((52358801119377166568341652 : Rat) / 471204792567720849901459779)
def q11EdgeS002G011082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G011082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G011082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G011082P06LogP1 : Rat := ((301450699674681649569 : Rat) / 4759644369370917675772321)
def q11EdgeS002G011082P06LogP2 : Rat := ((90872524334355111185291525727146917885761 : Rat) / 22654214522884280614842170669621238644943829727041)
def q11EdgeS002G011082P06LogP3 : Rat := ((27393586041795882599430649061543811060106540360118421376887009 : Rat) / 107826004596367036464325192725633026804676712544140763161580595868293032161)
def q11EdgeS002G011082P06LogP4 : Rat := ((8257815678897961843209485613002209832251767853824957105889503141811650482246549121 : Rat) / 513213435648861053977343135249257504890188390102808237563710470317608058457336496498454288566615681)
def q11EdgeS002G011082P06LogP5 : Rat := ((2489324314188346851386456361878555137085272247587156656550476665244016348976201805327861688914066978849 : Rat) / 2442713439271605311552669479643023531054275901051018172410150648874114949852290609047480885069674293579841174615118864365601)
def q11EdgeS002G011082P06LogP6 : Rat := ((750408556229274210613709874471829072122054129175459844157203152660892119786379128815214428641303578858870295029395552966081 : Rat) / 11626447267215765274194590357511529368973300289106201718582387829424123041937280423275481406574107934068489185290994280492792981789821289343380329921)
theorem q11EdgeS002G011082P06LogH6_exact : hsum (q11EdgeS002G011082P06LogY ^ 2) 6 0 = q11EdgeS002G011082P06LogH6 := by
  have hBridge1 : q11EdgeS002G011082P06LogY = N3.frac (-17362335663) (2181660919889) := rfl
  have hInt2 : (2181660919889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2181660919889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4759644369370917675772321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17362335663 : Int) * (-17362335663 : Int) * (4759644369370917675772321 : Int) = (301450699674681649569 : Int) * 2181660919889 * 2181660919889 := rfl
  have hBridge6 : (q11EdgeS002G011082P06LogY * q11EdgeS002G011082P06LogY) = N3.frac (301450699674681649569) (4759644369370917675772321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P06LogY ^ 2) = (q11EdgeS002G011082P06LogY * q11EdgeS002G011082P06LogY) := pow_two q11EdgeS002G011082P06LogY
  have hBridge8 : (q11EdgeS002G011082P06LogY ^ 2) = N3.frac (301450699674681649569) (4759644369370917675772321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G011082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G011082P06LogH5_exact : hsum (q11EdgeS002G011082P06LogY ^ 2) 5 1 = q11EdgeS002G011082P06LogH5 := by
  have hBridge1 : q11EdgeS002G011082P06LogY = N3.frac (-17362335663) (2181660919889) := rfl
  have hInt2 : (2181660919889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2181660919889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4759644369370917675772321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17362335663 : Int) * (-17362335663 : Int) * (4759644369370917675772321 : Int) = (301450699674681649569 : Int) * 2181660919889 * 2181660919889 := rfl
  have hBridge6 : (q11EdgeS002G011082P06LogY * q11EdgeS002G011082P06LogY) = N3.frac (301450699674681649569) (4759644369370917675772321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P06LogY ^ 2) = (q11EdgeS002G011082P06LogY * q11EdgeS002G011082P06LogY) := pow_two q11EdgeS002G011082P06LogY
  have hBridge8 : (q11EdgeS002G011082P06LogY ^ 2) = N3.frac (301450699674681649569) (4759644369370917675772321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4759644369370917675772321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (301450699674681649569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4759644369370917675772321 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G011082P06LogY ^ 2) * q11EdgeS002G011082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G011082P06LogY ^ 2) * q11EdgeS002G011082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G011082P06LogY ^ 2) * q11EdgeS002G011082P06LogH6)) = q11EdgeS002G011082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082P06LogY ^ 2) 5 0 q11EdgeS002G011082P06LogH6 q11EdgeS002G011082P06LogH5 q11EdgeS002G011082P06LogH6_exact hBridge32
theorem q11EdgeS002G011082P06LogH4_exact : hsum (q11EdgeS002G011082P06LogY ^ 2) 4 2 = q11EdgeS002G011082P06LogH4 := by
  have hBridge1 : q11EdgeS002G011082P06LogY = N3.frac (-17362335663) (2181660919889) := rfl
  have hInt2 : (2181660919889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2181660919889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4759644369370917675772321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17362335663 : Int) * (-17362335663 : Int) * (4759644369370917675772321 : Int) = (301450699674681649569 : Int) * 2181660919889 * 2181660919889 := rfl
  have hBridge6 : (q11EdgeS002G011082P06LogY * q11EdgeS002G011082P06LogY) = N3.frac (301450699674681649569) (4759644369370917675772321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P06LogY ^ 2) = (q11EdgeS002G011082P06LogY * q11EdgeS002G011082P06LogY) := pow_two q11EdgeS002G011082P06LogY
  have hBridge8 : (q11EdgeS002G011082P06LogY ^ 2) = N3.frac (301450699674681649569) (4759644369370917675772321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P06LogH4 = N3.frac (52358801119377166568341652) (471204792567720849901459779) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4759644369370917675772321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52356088063080094433495531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (301450699674681649569 : Int) * (1 : Int) * (52356088063080094433495531 : Int) = (301450699674681649569 : Int) * 4759644369370917675772321 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G011082P06LogY ^ 2) * q11EdgeS002G011082P06LogH5) = N3.frac (301450699674681649569) (52356088063080094433495531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52356088063080094433495531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (471204792567720849901459779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52356088063080094433495531 + (301450699674681649569 : Int) * 9) * (471204792567720849901459779 : Int) = (52358801119377166568341652 : Int) * 9 * 52356088063080094433495531 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G011082P06LogY ^ 2) * q11EdgeS002G011082P06LogH5)) = N3.frac (52358801119377166568341652) (471204792567720849901459779) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (471204792567720849901459779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (471204792567720849901459779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52358801119377166568341652 : Int) * 471204792567720849901459779 = (52358801119377166568341652 : Int) * 471204792567720849901459779 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G011082P06LogY ^ 2) * q11EdgeS002G011082P06LogH5)) = q11EdgeS002G011082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082P06LogY ^ 2) 4 1 q11EdgeS002G011082P06LogH5 q11EdgeS002G011082P06LogH4 q11EdgeS002G011082P06LogH5_exact hBridge32
theorem q11EdgeS002G011082P06LogH3_exact : hsum (q11EdgeS002G011082P06LogY ^ 2) 3 3 = q11EdgeS002G011082P06LogH3 := by
  have hBridge1 : q11EdgeS002G011082P06LogY = N3.frac (-17362335663) (2181660919889) := rfl
  have hInt2 : (2181660919889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2181660919889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4759644369370917675772321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17362335663 : Int) * (-17362335663 : Int) * (4759644369370917675772321 : Int) = (301450699674681649569 : Int) * 2181660919889 * 2181660919889 := rfl
  have hBridge6 : (q11EdgeS002G011082P06LogY * q11EdgeS002G011082P06LogY) = N3.frac (301450699674681649569) (4759644369370917675772321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P06LogY ^ 2) = (q11EdgeS002G011082P06LogY * q11EdgeS002G011082P06LogY) := pow_two q11EdgeS002G011082P06LogY
  have hBridge8 : (q11EdgeS002G011082P06LogY ^ 2) = N3.frac (301450699674681649569) (4759644369370917675772321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P06LogH3 = N3.frac (249208635882907191903409143842375282584294228534775) (1744374518262089607342847141560835375660674888982157) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082P06LogH4 = N3.frac (52358801119377166568341652) (471204792567720849901459779) := rfl
  have hInt19 : (4759644369370917675772321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (471204792567720849901459779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (249196359751727086763263877365833625094382126997451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (301450699674681649569 : Int) * (52358801119377166568341652 : Int) * (249196359751727086763263877365833625094382126997451 : Int) = (1753733025729305735038068077379641416014505332 : Int) * 4759644369370917675772321 * 471204792567720849901459779 := rfl
  have hBridge23 : ((q11EdgeS002G011082P06LogY ^ 2) * q11EdgeS002G011082P06LogH4) = N3.frac (1753733025729305735038068077379641416014505332) (249196359751727086763263877365833625094382126997451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (249196359751727086763263877365833625094382126997451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1744374518262089607342847141560835375660674888982157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 249196359751727086763263877365833625094382126997451 + (1753733025729305735038068077379641416014505332 : Int) * 7) * (1744374518262089607342847141560835375660674888982157 : Int) = (249208635882907191903409143842375282584294228534775 : Int) * 7 * 249196359751727086763263877365833625094382126997451 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G011082P06LogY ^ 2) * q11EdgeS002G011082P06LogH4)) = N3.frac (249208635882907191903409143842375282584294228534775) (1744374518262089607342847141560835375660674888982157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1744374518262089607342847141560835375660674888982157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1744374518262089607342847141560835375660674888982157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (249208635882907191903409143842375282584294228534775 : Int) * 1744374518262089607342847141560835375660674888982157 = (249208635882907191903409143842375282584294228534775 : Int) * 1744374518262089607342847141560835375660674888982157 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G011082P06LogY ^ 2) * q11EdgeS002G011082P06LogH4)) = q11EdgeS002G011082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082P06LogY ^ 2) 3 2 q11EdgeS002G011082P06LogH4 q11EdgeS002G011082P06LogH3 q11EdgeS002G011082P06LogH4_exact hBridge32
theorem q11EdgeS002G011082P06LogH2_exact : hsum (q11EdgeS002G011082P06LogY ^ 2) 2 4 = q11EdgeS002G011082P06LogH2 := by
  have hBridge1 : q11EdgeS002G011082P06LogY = N3.frac (-17362335663) (2181660919889) := rfl
  have hInt2 : (2181660919889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2181660919889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4759644369370917675772321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17362335663 : Int) * (-17362335663 : Int) * (4759644369370917675772321 : Int) = (301450699674681649569 : Int) * 2181660919889 * 2181660919889 := rfl
  have hBridge6 : (q11EdgeS002G011082P06LogY * q11EdgeS002G011082P06LogY) = N3.frac (301450699674681649569) (4759644369370917675772321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P06LogY ^ 2) = (q11EdgeS002G011082P06LogY * q11EdgeS002G011082P06LogY) := pow_two q11EdgeS002G011082P06LogY
  have hBridge8 : (q11EdgeS002G011082P06LogY ^ 2) = N3.frac (301450699674681649569) (4759644369370917675772321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P06LogH2 = N3.frac (8302977974508521184496518489553038070444295114779791752526491948192964786272) (41513011769601309038765199199368715319800534329494193817208529409292817381985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082P06LogH3 = N3.frac (249208635882907191903409143842375282584294228534775) (1744374518262089607342847141560835375660674888982157) := rfl
  have hInt19 : (4759644369370917675772321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1744374518262089607342847141560835375660674888982157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8302602353920261807753039839873743063960106865898838763441705881858563476397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (301450699674681649569 : Int) * (249208635882907191903409143842375282584294228534775 : Int) * (8302602353920261807753039839873743063960106865898838763441705881858563476397 : Int) = (75124117651875348695729935859001296837649776190597816957213266880261975 : Int) * 4759644369370917675772321 * 1744374518262089607342847141560835375660674888982157 := rfl
  have hBridge23 : ((q11EdgeS002G011082P06LogY ^ 2) * q11EdgeS002G011082P06LogH3) = N3.frac (75124117651875348695729935859001296837649776190597816957213266880261975) (8302602353920261807753039839873743063960106865898838763441705881858563476397) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8302602353920261807753039839873743063960106865898838763441705881858563476397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (41513011769601309038765199199368715319800534329494193817208529409292817381985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8302602353920261807753039839873743063960106865898838763441705881858563476397 + (75124117651875348695729935859001296837649776190597816957213266880261975 : Int) * 5) * (41513011769601309038765199199368715319800534329494193817208529409292817381985 : Int) = (8302977974508521184496518489553038070444295114779791752526491948192964786272 : Int) * 5 * 8302602353920261807753039839873743063960106865898838763441705881858563476397 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G011082P06LogY ^ 2) * q11EdgeS002G011082P06LogH3)) = N3.frac (8302977974508521184496518489553038070444295114779791752526491948192964786272) (41513011769601309038765199199368715319800534329494193817208529409292817381985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (41513011769601309038765199199368715319800534329494193817208529409292817381985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (41513011769601309038765199199368715319800534329494193817208529409292817381985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8302977974508521184496518489553038070444295114779791752526491948192964786272 : Int) * 41513011769601309038765199199368715319800534329494193817208529409292817381985 = (8302977974508521184496518489553038070444295114779791752526491948192964786272 : Int) * 41513011769601309038765199199368715319800534329494193817208529409292817381985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G011082P06LogY ^ 2) * q11EdgeS002G011082P06LogH3)) = q11EdgeS002G011082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082P06LogY ^ 2) 2 3 q11EdgeS002G011082P06LogH3 q11EdgeS002G011082P06LogH2 q11EdgeS002G011082P06LogH3_exact hBridge32
theorem q11EdgeS002G011082P06LogH1_exact : hsum (q11EdgeS002G011082P06LogY ^ 2) 1 5 = q11EdgeS002G011082P06LogH1 := by
  have hBridge1 : q11EdgeS002G011082P06LogY = N3.frac (-17362335663) (2181660919889) := rfl
  have hInt2 : (2181660919889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2181660919889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4759644369370917675772321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17362335663 : Int) * (-17362335663 : Int) * (4759644369370917675772321 : Int) = (301450699674681649569 : Int) * 2181660919889 * 2181660919889 := rfl
  have hBridge6 : (q11EdgeS002G011082P06LogY * q11EdgeS002G011082P06LogY) = N3.frac (301450699674681649569) (4759644369370917675772321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P06LogY ^ 2) = (q11EdgeS002G011082P06LogY * q11EdgeS002G011082P06LogY) := pow_two q11EdgeS002G011082P06LogY
  have hBridge8 : (q11EdgeS002G011082P06LogY ^ 2) = N3.frac (301450699674681649569) (4759644369370917675772321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P06LogH1 = N3.frac (197594681540370902975583204871863774623944064777646557863951446944595847054172602269829453265604787489) (592761518174434517343831321212892418148167590568743514386085593216837307518223653455714703294441111555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082P06LogH2 = N3.frac (8302977974508521184496518489553038070444295114779791752526491948192964786272) (41513011769601309038765199199368715319800534329494193817208529409292817381985) := rfl
  have hInt19 : (4759644369370917675772321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (41513011769601309038765199199368715319800534329494193817208529409292817381985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (197587172724811505781277107070964139382722530189581171462028531072279102506074551151904901098147037185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (301450699674681649569 : Int) * (8302977974508521184496518489553038070444295114779791752526491948192964786272 : Int) * (197587172724811505781277107070964139382722530189581171462028531072279102506074551151904901098147037185 : Int) = (2502938519799064768699266966545080407178196021795467307638624105581516032683705974850722485916768 : Int) * 4759644369370917675772321 * 41513011769601309038765199199368715319800534329494193817208529409292817381985 := rfl
  have hBridge23 : ((q11EdgeS002G011082P06LogY ^ 2) * q11EdgeS002G011082P06LogH2) = N3.frac (2502938519799064768699266966545080407178196021795467307638624105581516032683705974850722485916768) (197587172724811505781277107070964139382722530189581171462028531072279102506074551151904901098147037185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (197587172724811505781277107070964139382722530189581171462028531072279102506074551151904901098147037185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (592761518174434517343831321212892418148167590568743514386085593216837307518223653455714703294441111555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 197587172724811505781277107070964139382722530189581171462028531072279102506074551151904901098147037185 + (2502938519799064768699266966545080407178196021795467307638624105581516032683705974850722485916768 : Int) * 3) * (592761518174434517343831321212892418148167590568743514386085593216837307518223653455714703294441111555 : Int) = (197594681540370902975583204871863774623944064777646557863951446944595847054172602269829453265604787489 : Int) * 3 * 197587172724811505781277107070964139382722530189581171462028531072279102506074551151904901098147037185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G011082P06LogY ^ 2) * q11EdgeS002G011082P06LogH2)) = N3.frac (197594681540370902975583204871863774623944064777646557863951446944595847054172602269829453265604787489) (592761518174434517343831321212892418148167590568743514386085593216837307518223653455714703294441111555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (592761518174434517343831321212892418148167590568743514386085593216837307518223653455714703294441111555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (592761518174434517343831321212892418148167590568743514386085593216837307518223653455714703294441111555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (197594681540370902975583204871863774623944064777646557863951446944595847054172602269829453265604787489 : Int) * 592761518174434517343831321212892418148167590568743514386085593216837307518223653455714703294441111555 = (197594681540370902975583204871863774623944064777646557863951446944595847054172602269829453265604787489 : Int) * 592761518174434517343831321212892418148167590568743514386085593216837307518223653455714703294441111555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G011082P06LogY ^ 2) * q11EdgeS002G011082P06LogH2)) = q11EdgeS002G011082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082P06LogY ^ 2) 1 4 q11EdgeS002G011082P06LogH2 q11EdgeS002G011082P06LogH1 q11EdgeS002G011082P06LogH2_exact hBridge32
theorem q11EdgeS002G011082P06LogH0_exact : hsum (q11EdgeS002G011082P06LogY ^ 2) 0 6 = q11EdgeS002G011082P06LogH0 := by
  have hBridge1 : q11EdgeS002G011082P06LogY = N3.frac (-17362335663) (2181660919889) := rfl
  have hInt2 : (2181660919889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2181660919889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4759644369370917675772321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17362335663 : Int) * (-17362335663 : Int) * (4759644369370917675772321 : Int) = (301450699674681649569 : Int) * 2181660919889 * 2181660919889 := rfl
  have hBridge6 : (q11EdgeS002G011082P06LogY * q11EdgeS002G011082P06LogY) = N3.frac (301450699674681649569) (4759644369370917675772321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P06LogY ^ 2) = (q11EdgeS002G011082P06LogY * q11EdgeS002G011082P06LogY) := pow_two q11EdgeS002G011082P06LogY
  have hBridge8 : (q11EdgeS002G011082P06LogY ^ 2) = N3.frac (301450699674681649569) (4759644369370917675772321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P06LogH0 = N3.frac (940464529137902158518147406133140372811724864281042949797478667043681194161022578394233949110458455789910800605728930185237132) (940444674119568044947777749662564059455896221904641996377907999816534255693131884483280140751824603028238852226820762780756385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082P06LogH1 = N3.frac (197594681540370902975583204871863774623944064777646557863951446944595847054172602269829453265604787489) (592761518174434517343831321212892418148167590568743514386085593216837307518223653455714703294441111555) := rfl
  have hInt19 : (4759644369370917675772321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (592761518174434517343831321212892418148167590568743514386085593216837307518223653455714703294441111555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (940444674119568044947777749662564059455896221904641996377907999816534255693131884483280140751824603028238852226820762780756385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (301450699674681649569 : Int) * (197594681540370902975583204871863774623944064777646557863951446944595847054172602269829453265604787489 : Int) * (940444674119568044947777749662564059455896221904641996377907999816534255693131884483280140751824603028238852226820762780756385 : Int) = (19855018334113570369656470576313355828642376400953419570667227146938467890693910953808358633852761671948378908167404480747 : Int) * 4759644369370917675772321 * 592761518174434517343831321212892418148167590568743514386085593216837307518223653455714703294441111555 := rfl
  have hBridge23 : ((q11EdgeS002G011082P06LogY ^ 2) * q11EdgeS002G011082P06LogH1) = N3.frac (19855018334113570369656470576313355828642376400953419570667227146938467890693910953808358633852761671948378908167404480747) (940444674119568044947777749662564059455896221904641996377907999816534255693131884483280140751824603028238852226820762780756385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (940444674119568044947777749662564059455896221904641996377907999816534255693131884483280140751824603028238852226820762780756385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (940444674119568044947777749662564059455896221904641996377907999816534255693131884483280140751824603028238852226820762780756385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 940444674119568044947777749662564059455896221904641996377907999816534255693131884483280140751824603028238852226820762780756385 + (19855018334113570369656470576313355828642376400953419570667227146938467890693910953808358633852761671948378908167404480747 : Int) * 1) * (940444674119568044947777749662564059455896221904641996377907999816534255693131884483280140751824603028238852226820762780756385 : Int) = (940464529137902158518147406133140372811724864281042949797478667043681194161022578394233949110458455789910800605728930185237132 : Int) * 1 * 940444674119568044947777749662564059455896221904641996377907999816534255693131884483280140751824603028238852226820762780756385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G011082P06LogY ^ 2) * q11EdgeS002G011082P06LogH1)) = N3.frac (940464529137902158518147406133140372811724864281042949797478667043681194161022578394233949110458455789910800605728930185237132) (940444674119568044947777749662564059455896221904641996377907999816534255693131884483280140751824603028238852226820762780756385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (940444674119568044947777749662564059455896221904641996377907999816534255693131884483280140751824603028238852226820762780756385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (940444674119568044947777749662564059455896221904641996377907999816534255693131884483280140751824603028238852226820762780756385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (940464529137902158518147406133140372811724864281042949797478667043681194161022578394233949110458455789910800605728930185237132 : Int) * 940444674119568044947777749662564059455896221904641996377907999816534255693131884483280140751824603028238852226820762780756385 = (940464529137902158518147406133140372811724864281042949797478667043681194161022578394233949110458455789910800605728930185237132 : Int) * 940444674119568044947777749662564059455896221904641996377907999816534255693131884483280140751824603028238852226820762780756385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G011082P06LogY ^ 2) * q11EdgeS002G011082P06LogH1)) = q11EdgeS002G011082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082P06LogY ^ 2) 0 5 q11EdgeS002G011082P06LogH1 q11EdgeS002G011082P06LogH0 q11EdgeS002G011082P06LogH1_exact hBridge32
theorem q11EdgeS002G011082P06LogP0_exact : (q11EdgeS002G011082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G011082P06LogP0 := by
  have hBridge1 : q11EdgeS002G011082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G011082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G011082P06LogP1_exact : (q11EdgeS002G011082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G011082P06LogP1 := by
  have hBridge1 : q11EdgeS002G011082P06LogP1 = N3.frac (301450699674681649569) (4759644369370917675772321) := rfl
  have hBridge2 : q11EdgeS002G011082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G011082P06LogY = N3.frac (-17362335663) (2181660919889) := rfl
  have hInt4 : (2181660919889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2181660919889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4759644369370917675772321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17362335663 : Int) * (-17362335663 : Int) * (4759644369370917675772321 : Int) = (301450699674681649569 : Int) * 2181660919889 * 2181660919889 := rfl
  have hBridge8 : (q11EdgeS002G011082P06LogY * q11EdgeS002G011082P06LogY) = N3.frac (301450699674681649569) (4759644369370917675772321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P06LogY ^ 2) = (q11EdgeS002G011082P06LogY * q11EdgeS002G011082P06LogY) := pow_two q11EdgeS002G011082P06LogY
  have hBridge10 : (q11EdgeS002G011082P06LogY ^ 2) = N3.frac (301450699674681649569) (4759644369370917675772321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4759644369370917675772321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4759644369370917675772321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (301450699674681649569 : Int) * (4759644369370917675772321 : Int) = (301450699674681649569 : Int) * 1 * 4759644369370917675772321 := rfl
  have hBridge15 : (q11EdgeS002G011082P06LogP0 * (q11EdgeS002G011082P06LogY ^ 2)) = N3.frac (301450699674681649569) (4759644369370917675772321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4759644369370917675772321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4759644369370917675772321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (301450699674681649569 : Int) * 4759644369370917675772321 = (301450699674681649569 : Int) * 4759644369370917675772321 := rfl
  have hBridge19 : (q11EdgeS002G011082P06LogP0 * (q11EdgeS002G011082P06LogY ^ 2)) = q11EdgeS002G011082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P06LogY ^ 2) 0 q11EdgeS002G011082P06LogP0 q11EdgeS002G011082P06LogP1 q11EdgeS002G011082P06LogP0_exact hBridge19
theorem q11EdgeS002G011082P06LogP2_exact : (q11EdgeS002G011082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G011082P06LogP2 := by
  have hBridge1 : q11EdgeS002G011082P06LogP2 = N3.frac (90872524334355111185291525727146917885761) (22654214522884280614842170669621238644943829727041) := rfl
  have hBridge2 : q11EdgeS002G011082P06LogP1 = N3.frac (301450699674681649569) (4759644369370917675772321) := rfl
  have hBridge3 : q11EdgeS002G011082P06LogY = N3.frac (-17362335663) (2181660919889) := rfl
  have hInt4 : (2181660919889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2181660919889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4759644369370917675772321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17362335663 : Int) * (-17362335663 : Int) * (4759644369370917675772321 : Int) = (301450699674681649569 : Int) * 2181660919889 * 2181660919889 := rfl
  have hBridge8 : (q11EdgeS002G011082P06LogY * q11EdgeS002G011082P06LogY) = N3.frac (301450699674681649569) (4759644369370917675772321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P06LogY ^ 2) = (q11EdgeS002G011082P06LogY * q11EdgeS002G011082P06LogY) := pow_two q11EdgeS002G011082P06LogY
  have hBridge10 : (q11EdgeS002G011082P06LogY ^ 2) = N3.frac (301450699674681649569) (4759644369370917675772321) := hBridge9.trans hBridge8
  have hInt11 : (4759644369370917675772321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4759644369370917675772321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22654214522884280614842170669621238644943829727041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (301450699674681649569 : Int) * (301450699674681649569 : Int) * (22654214522884280614842170669621238644943829727041 : Int) = (90872524334355111185291525727146917885761 : Int) * 4759644369370917675772321 * 4759644369370917675772321 := rfl
  have hBridge15 : (q11EdgeS002G011082P06LogP1 * (q11EdgeS002G011082P06LogY ^ 2)) = N3.frac (90872524334355111185291525727146917885761) (22654214522884280614842170669621238644943829727041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22654214522884280614842170669621238644943829727041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22654214522884280614842170669621238644943829727041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (90872524334355111185291525727146917885761 : Int) * 22654214522884280614842170669621238644943829727041 = (90872524334355111185291525727146917885761 : Int) * 22654214522884280614842170669621238644943829727041 := rfl
  have hBridge19 : (q11EdgeS002G011082P06LogP1 * (q11EdgeS002G011082P06LogY ^ 2)) = q11EdgeS002G011082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P06LogY ^ 2) 1 q11EdgeS002G011082P06LogP1 q11EdgeS002G011082P06LogP2 q11EdgeS002G011082P06LogP1_exact hBridge19
theorem q11EdgeS002G011082P06LogP3_exact : (q11EdgeS002G011082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G011082P06LogP3 := by
  have hBridge1 : q11EdgeS002G011082P06LogP3 = N3.frac (27393586041795882599430649061543811060106540360118421376887009) (107826004596367036464325192725633026804676712544140763161580595868293032161) := rfl
  have hBridge2 : q11EdgeS002G011082P06LogP2 = N3.frac (90872524334355111185291525727146917885761) (22654214522884280614842170669621238644943829727041) := rfl
  have hBridge3 : q11EdgeS002G011082P06LogY = N3.frac (-17362335663) (2181660919889) := rfl
  have hInt4 : (2181660919889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2181660919889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4759644369370917675772321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17362335663 : Int) * (-17362335663 : Int) * (4759644369370917675772321 : Int) = (301450699674681649569 : Int) * 2181660919889 * 2181660919889 := rfl
  have hBridge8 : (q11EdgeS002G011082P06LogY * q11EdgeS002G011082P06LogY) = N3.frac (301450699674681649569) (4759644369370917675772321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P06LogY ^ 2) = (q11EdgeS002G011082P06LogY * q11EdgeS002G011082P06LogY) := pow_two q11EdgeS002G011082P06LogY
  have hBridge10 : (q11EdgeS002G011082P06LogY ^ 2) = N3.frac (301450699674681649569) (4759644369370917675772321) := hBridge9.trans hBridge8
  have hInt11 : (22654214522884280614842170669621238644943829727041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4759644369370917675772321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (107826004596367036464325192725633026804676712544140763161580595868293032161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90872524334355111185291525727146917885761 : Int) * (301450699674681649569 : Int) * (107826004596367036464325192725633026804676712544140763161580595868293032161 : Int) = (27393586041795882599430649061543811060106540360118421376887009 : Int) * 22654214522884280614842170669621238644943829727041 * 4759644369370917675772321 := rfl
  have hBridge15 : (q11EdgeS002G011082P06LogP2 * (q11EdgeS002G011082P06LogY ^ 2)) = N3.frac (27393586041795882599430649061543811060106540360118421376887009) (107826004596367036464325192725633026804676712544140763161580595868293032161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (107826004596367036464325192725633026804676712544140763161580595868293032161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (107826004596367036464325192725633026804676712544140763161580595868293032161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27393586041795882599430649061543811060106540360118421376887009 : Int) * 107826004596367036464325192725633026804676712544140763161580595868293032161 = (27393586041795882599430649061543811060106540360118421376887009 : Int) * 107826004596367036464325192725633026804676712544140763161580595868293032161 := rfl
  have hBridge19 : (q11EdgeS002G011082P06LogP2 * (q11EdgeS002G011082P06LogY ^ 2)) = q11EdgeS002G011082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P06LogY ^ 2) 2 q11EdgeS002G011082P06LogP2 q11EdgeS002G011082P06LogP3 q11EdgeS002G011082P06LogP2_exact hBridge19
theorem q11EdgeS002G011082P06LogP4_exact : (q11EdgeS002G011082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G011082P06LogP4 := by
  have hBridge1 : q11EdgeS002G011082P06LogP4 = N3.frac (8257815678897961843209485613002209832251767853824957105889503141811650482246549121) (513213435648861053977343135249257504890188390102808237563710470317608058457336496498454288566615681) := rfl
  have hBridge2 : q11EdgeS002G011082P06LogP3 = N3.frac (27393586041795882599430649061543811060106540360118421376887009) (107826004596367036464325192725633026804676712544140763161580595868293032161) := rfl
  have hBridge3 : q11EdgeS002G011082P06LogY = N3.frac (-17362335663) (2181660919889) := rfl
  have hInt4 : (2181660919889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2181660919889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4759644369370917675772321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17362335663 : Int) * (-17362335663 : Int) * (4759644369370917675772321 : Int) = (301450699674681649569 : Int) * 2181660919889 * 2181660919889 := rfl
  have hBridge8 : (q11EdgeS002G011082P06LogY * q11EdgeS002G011082P06LogY) = N3.frac (301450699674681649569) (4759644369370917675772321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P06LogY ^ 2) = (q11EdgeS002G011082P06LogY * q11EdgeS002G011082P06LogY) := pow_two q11EdgeS002G011082P06LogY
  have hBridge10 : (q11EdgeS002G011082P06LogY ^ 2) = N3.frac (301450699674681649569) (4759644369370917675772321) := hBridge9.trans hBridge8
  have hInt11 : (107826004596367036464325192725633026804676712544140763161580595868293032161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4759644369370917675772321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (513213435648861053977343135249257504890188390102808237563710470317608058457336496498454288566615681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27393586041795882599430649061543811060106540360118421376887009 : Int) * (301450699674681649569 : Int) * (513213435648861053977343135249257504890188390102808237563710470317608058457336496498454288566615681 : Int) = (8257815678897961843209485613002209832251767853824957105889503141811650482246549121 : Int) * 107826004596367036464325192725633026804676712544140763161580595868293032161 * 4759644369370917675772321 := rfl
  have hBridge15 : (q11EdgeS002G011082P06LogP3 * (q11EdgeS002G011082P06LogY ^ 2)) = N3.frac (8257815678897961843209485613002209832251767853824957105889503141811650482246549121) (513213435648861053977343135249257504890188390102808237563710470317608058457336496498454288566615681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (513213435648861053977343135249257504890188390102808237563710470317608058457336496498454288566615681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (513213435648861053977343135249257504890188390102808237563710470317608058457336496498454288566615681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8257815678897961843209485613002209832251767853824957105889503141811650482246549121 : Int) * 513213435648861053977343135249257504890188390102808237563710470317608058457336496498454288566615681 = (8257815678897961843209485613002209832251767853824957105889503141811650482246549121 : Int) * 513213435648861053977343135249257504890188390102808237563710470317608058457336496498454288566615681 := rfl
  have hBridge19 : (q11EdgeS002G011082P06LogP3 * (q11EdgeS002G011082P06LogY ^ 2)) = q11EdgeS002G011082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P06LogY ^ 2) 3 q11EdgeS002G011082P06LogP3 q11EdgeS002G011082P06LogP4 q11EdgeS002G011082P06LogP3_exact hBridge19
theorem q11EdgeS002G011082P06LogP5_exact : (q11EdgeS002G011082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G011082P06LogP5 := by
  have hBridge1 : q11EdgeS002G011082P06LogP5 = N3.frac (2489324314188346851386456361878555137085272247587156656550476665244016348976201805327861688914066978849) (2442713439271605311552669479643023531054275901051018172410150648874114949852290609047480885069674293579841174615118864365601) := rfl
  have hBridge2 : q11EdgeS002G011082P06LogP4 = N3.frac (8257815678897961843209485613002209832251767853824957105889503141811650482246549121) (513213435648861053977343135249257504890188390102808237563710470317608058457336496498454288566615681) := rfl
  have hBridge3 : q11EdgeS002G011082P06LogY = N3.frac (-17362335663) (2181660919889) := rfl
  have hInt4 : (2181660919889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2181660919889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4759644369370917675772321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17362335663 : Int) * (-17362335663 : Int) * (4759644369370917675772321 : Int) = (301450699674681649569 : Int) * 2181660919889 * 2181660919889 := rfl
  have hBridge8 : (q11EdgeS002G011082P06LogY * q11EdgeS002G011082P06LogY) = N3.frac (301450699674681649569) (4759644369370917675772321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P06LogY ^ 2) = (q11EdgeS002G011082P06LogY * q11EdgeS002G011082P06LogY) := pow_two q11EdgeS002G011082P06LogY
  have hBridge10 : (q11EdgeS002G011082P06LogY ^ 2) = N3.frac (301450699674681649569) (4759644369370917675772321) := hBridge9.trans hBridge8
  have hInt11 : (513213435648861053977343135249257504890188390102808237563710470317608058457336496498454288566615681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4759644369370917675772321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2442713439271605311552669479643023531054275901051018172410150648874114949852290609047480885069674293579841174615118864365601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8257815678897961843209485613002209832251767853824957105889503141811650482246549121 : Int) * (301450699674681649569 : Int) * (2442713439271605311552669479643023531054275901051018172410150648874114949852290609047480885069674293579841174615118864365601 : Int) = (2489324314188346851386456361878555137085272247587156656550476665244016348976201805327861688914066978849 : Int) * 513213435648861053977343135249257504890188390102808237563710470317608058457336496498454288566615681 * 4759644369370917675772321 := rfl
  have hBridge15 : (q11EdgeS002G011082P06LogP4 * (q11EdgeS002G011082P06LogY ^ 2)) = N3.frac (2489324314188346851386456361878555137085272247587156656550476665244016348976201805327861688914066978849) (2442713439271605311552669479643023531054275901051018172410150648874114949852290609047480885069674293579841174615118864365601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2442713439271605311552669479643023531054275901051018172410150648874114949852290609047480885069674293579841174615118864365601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2442713439271605311552669479643023531054275901051018172410150648874114949852290609047480885069674293579841174615118864365601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2489324314188346851386456361878555137085272247587156656550476665244016348976201805327861688914066978849 : Int) * 2442713439271605311552669479643023531054275901051018172410150648874114949852290609047480885069674293579841174615118864365601 = (2489324314188346851386456361878555137085272247587156656550476665244016348976201805327861688914066978849 : Int) * 2442713439271605311552669479643023531054275901051018172410150648874114949852290609047480885069674293579841174615118864365601 := rfl
  have hBridge19 : (q11EdgeS002G011082P06LogP4 * (q11EdgeS002G011082P06LogY ^ 2)) = q11EdgeS002G011082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P06LogY ^ 2) 4 q11EdgeS002G011082P06LogP4 q11EdgeS002G011082P06LogP5 q11EdgeS002G011082P06LogP4_exact hBridge19
theorem q11EdgeS002G011082P06LogP6_exact : (q11EdgeS002G011082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G011082P06LogP6 := by
  have hBridge1 : q11EdgeS002G011082P06LogP6 = N3.frac (750408556229274210613709874471829072122054129175459844157203152660892119786379128815214428641303578858870295029395552966081) (11626447267215765274194590357511529368973300289106201718582387829424123041937280423275481406574107934068489185290994280492792981789821289343380329921) := rfl
  have hBridge2 : q11EdgeS002G011082P06LogP5 = N3.frac (2489324314188346851386456361878555137085272247587156656550476665244016348976201805327861688914066978849) (2442713439271605311552669479643023531054275901051018172410150648874114949852290609047480885069674293579841174615118864365601) := rfl
  have hBridge3 : q11EdgeS002G011082P06LogY = N3.frac (-17362335663) (2181660919889) := rfl
  have hInt4 : (2181660919889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2181660919889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4759644369370917675772321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17362335663 : Int) * (-17362335663 : Int) * (4759644369370917675772321 : Int) = (301450699674681649569 : Int) * 2181660919889 * 2181660919889 := rfl
  have hBridge8 : (q11EdgeS002G011082P06LogY * q11EdgeS002G011082P06LogY) = N3.frac (301450699674681649569) (4759644369370917675772321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P06LogY ^ 2) = (q11EdgeS002G011082P06LogY * q11EdgeS002G011082P06LogY) := pow_two q11EdgeS002G011082P06LogY
  have hBridge10 : (q11EdgeS002G011082P06LogY ^ 2) = N3.frac (301450699674681649569) (4759644369370917675772321) := hBridge9.trans hBridge8
  have hInt11 : (2442713439271605311552669479643023531054275901051018172410150648874114949852290609047480885069674293579841174615118864365601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4759644369370917675772321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11626447267215765274194590357511529368973300289106201718582387829424123041937280423275481406574107934068489185290994280492792981789821289343380329921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2489324314188346851386456361878555137085272247587156656550476665244016348976201805327861688914066978849 : Int) * (301450699674681649569 : Int) * (11626447267215765274194590357511529368973300289106201718582387829424123041937280423275481406574107934068489185290994280492792981789821289343380329921 : Int) = (750408556229274210613709874471829072122054129175459844157203152660892119786379128815214428641303578858870295029395552966081 : Int) * 2442713439271605311552669479643023531054275901051018172410150648874114949852290609047480885069674293579841174615118864365601 * 4759644369370917675772321 := rfl
  have hBridge15 : (q11EdgeS002G011082P06LogP5 * (q11EdgeS002G011082P06LogY ^ 2)) = N3.frac (750408556229274210613709874471829072122054129175459844157203152660892119786379128815214428641303578858870295029395552966081) (11626447267215765274194590357511529368973300289106201718582387829424123041937280423275481406574107934068489185290994280492792981789821289343380329921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11626447267215765274194590357511529368973300289106201718582387829424123041937280423275481406574107934068489185290994280492792981789821289343380329921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11626447267215765274194590357511529368973300289106201718582387829424123041937280423275481406574107934068489185290994280492792981789821289343380329921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (750408556229274210613709874471829072122054129175459844157203152660892119786379128815214428641303578858870295029395552966081 : Int) * 11626447267215765274194590357511529368973300289106201718582387829424123041937280423275481406574107934068489185290994280492792981789821289343380329921 = (750408556229274210613709874471829072122054129175459844157203152660892119786379128815214428641303578858870295029395552966081 : Int) * 11626447267215765274194590357511529368973300289106201718582387829424123041937280423275481406574107934068489185290994280492792981789821289343380329921 := rfl
  have hBridge19 : (q11EdgeS002G011082P06LogP5 * (q11EdgeS002G011082P06LogY ^ 2)) = q11EdgeS002G011082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P06LogY ^ 2) 5 q11EdgeS002G011082P06LogP5 q11EdgeS002G011082P06LogP6 q11EdgeS002G011082P06LogP5_exact hBridge19
def q11EdgeS002G011082P06LogPositive : QI := ⟨((372311252391 : Rat) / 549755813888), ((46538906549 : Rat) / 68719476736)⟩
theorem q11EdgeS002G011082P06LogPositive_exact : logPos q11EdgeS002G011082P06LogArgument q11EdgeS002G011082P06LogK = q11EdgeS002G011082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G011082P06LogArgument q11EdgeS002G011082P06LogK q11EdgeS002G011082P06LogDown q11EdgeS002G011082P06LogUp q11EdgeS002G011082P06LogY q11EdgeS002G011082P06LogH0 q11EdgeS002G011082P06LogP6 q11EdgeS002G011082P06LogPositive
    q11EdgeS002G011082P06LogDown_exact q11EdgeS002G011082P06LogUp_exact q11EdgeS002G011082P06LogY_exact q11EdgeS002G011082P06LogH0_exact q11EdgeS002G011082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P06LogDown = N3.frac (1082149292113) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G011082P06LogUp = N3.frac (541074646057) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G011082P06LogY = N3.frac (-17362335663) (2181660919889) := rfl
  have hBridge7 : q11EdgeS002G011082P06LogH0 = N3.frac (940464529137902158518147406133140372811724864281042949797478667043681194161022578394233949110458455789910800605728930185237132) (940444674119568044947777749662564059455896221904641996377907999816534255693131884483280140751824603028238852226820762780756385) := rfl
  have hBridge8 : q11EdgeS002G011082P06LogP6 = N3.frac (750408556229274210613709874471829072122054129175459844157203152660892119786379128815214428641303578858870295029395552966081) (11626447267215765274194590357511529368973300289106201718582387829424123041937280423275481406574107934068489185290994280492792981789821289343380329921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1082149292113 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1082149292112 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G011082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2181660919889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2181660919888 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-17362335663 : Int) * 1 < (0 : Int) * 2181660919889 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17362335662 rfl
  have hBridge16 : q11EdgeS002G011082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G011082P06LogY) = N3.frac (17362335663) (2181660919889) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-17362335663) (2181660919889))
  have hInt18 : (2181660919889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (940444674119568044947777749662564059455896221904641996377907999816534255693131884483280140751824603028238852226820762780756385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2051731392844407652116098104295155865298940640305400929457048172957152167507358042401189037312711059497769829392775321406189628526310241265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-17362335663 : Int) * (940464529137902158518147406133140372811724864281042949797478667043681194161022578394233949110458455789910800605728930185237132 : Int) * (2051731392844407652116098104295155865298940640305400929457048172957152167507358042401189037312711059497769829392775321406189628526310241265 : Int) = (-16328660834037501291844309942196368021054126195650586862103482488294208776184349677402421368205839973241077128945729406665979853035438516 : Int) * 2181660919889 * 940444674119568044947777749662564059455896221904641996377907999816534255693131884483280140751824603028238852226820762780756385 := rfl
  have hBridge22 : (q11EdgeS002G011082P06LogY * q11EdgeS002G011082P06LogH0) = N3.frac (-16328660834037501291844309942196368021054126195650586862103482488294208776184349677402421368205839973241077128945729406665979853035438516) (2051731392844407652116098104295155865298940640305400929457048172957152167507358042401189037312711059497769829392775321406189628526310241265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2051731392844407652116098104295155865298940640305400929457048172957152167507358042401189037312711059497769829392775321406189628526310241265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2051731392844407652116098104295155865298940640305400929457048172957152167507358042401189037312711059497769829392775321406189628526310241265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-16328660834037501291844309942196368021054126195650586862103482488294208776184349677402421368205839973241077128945729406665979853035438516 : Int) * (2051731392844407652116098104295155865298940640305400929457048172957152167507358042401189037312711059497769829392775321406189628526310241265 : Int) = (-32657321668075002583688619884392736042108252391301173724206964976588417552368699354804842736411679946482154257891458813331959706070877032 : Int) * 1 * 2051731392844407652116098104295155865298940640305400929457048172957152167507358042401189037312711059497769829392775321406189628526310241265 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G011082P06LogY * q11EdgeS002G011082P06LogH0)) = N3.frac (-32657321668075002583688619884392736042108252391301173724206964976588417552368699354804842736411679946482154257891458813331959706070877032) (2051731392844407652116098104295155865298940640305400929457048172957152167507358042401189037312711059497769829392775321406189628526310241265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2181660919889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11626447267215765274194590357511529368973300289106201718582387829424123041937280423275481406574107934068489185290994280492792981789821289343380329921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25364965640034896659942472312956132544037530004211665686977244936975590296800008132886138051925783927489433478310398750127344424886424739765795163368237170698769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17362335663 : Int) * (750408556229274210613709874471829072122054129175459844157203152660892119786379128815214428641303578858870295029395552966081 : Int) * (25364965640034896659942472312956132544037530004211665686977244936975590296800008132886138051925783927489433478310398750127344424886424739765795163368237170698769 : Int) = (13028845237639868431544588070277491187744939495799495236635030475780240596762718289867268411391073762030896567280206042596593575646703 : Int) * 2181660919889 * 11626447267215765274194590357511529368973300289106201718582387829424123041937280423275481406574107934068489185290994280492792981789821289343380329921 := rfl
  have hBridge32 : ((-q11EdgeS002G011082P06LogY) * q11EdgeS002G011082P06LogP6) = N3.frac (13028845237639868431544588070277491187744939495799495236635030475780240596762718289867268411391073762030896567280206042596593575646703) (25364965640034896659942472312956132544037530004211665686977244936975590296800008132886138051925783927489433478310398750127344424886424739765795163368237170698769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2181660919889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2181660919889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4759644369370917675772321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-17362335663 : Int) * (-17362335663 : Int) * (4759644369370917675772321 : Int) = (301450699674681649569 : Int) * 2181660919889 * 2181660919889 := rfl
  have hBridge37 : (q11EdgeS002G011082P06LogY * q11EdgeS002G011082P06LogY) = N3.frac (301450699674681649569) (4759644369370917675772321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G011082P06LogY ^ 2) = (q11EdgeS002G011082P06LogY * q11EdgeS002G011082P06LogY) := pow_two q11EdgeS002G011082P06LogY
  have hBridge39 : (q11EdgeS002G011082P06LogY ^ 2) = N3.frac (301450699674681649569) (4759644369370917675772321) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4759644369370917675772321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4759644369370917675772321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4759644369370917675772321 - (301450699674681649569 : Int) * 1) * (4759644369370917675772321 : Int) = (4759342918671242994122752 : Int) * 1 * 4759644369370917675772321 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G011082P06LogY ^ 2)) = N3.frac (4759342918671242994122752) (4759644369370917675772321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (25364965640034896659942472312956132544037530004211665686977244936975590296800008132886138051925783927489433478310398750127344424886424739765795163368237170698769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4759644369370917675772321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (25363359157271474696811126563552551440140350770281184062249531851652887456584920633637682160495338767240467835992152028258878858959403626162207778364785927651328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4759342918671242994122752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (13028845237639868431544588070277491187744939495799495236635030475780240596762718289867268411391073762030896567280206042596593575646703 : Int) * 4759644369370917675772321 * (25363359157271474696811126563552551440140350770281184062249531851652887456584920633637682160495338767240467835992152028258878858959403626162207778364785927651328 : Int) = (13028845237639868431544588070277491187744939495799495236635030475780240596762718289867268411391073762030896567280206042596593575646703 : Int) * 25364965640034896659942472312956132544037530004211665686977244936975590296800008132886138051925783927489433478310398750127344424886424739765795163368237170698769 * (4759342918671242994122752 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G011082P06LogY) * q11EdgeS002G011082P06LogP6) / ((1 : Rat) - (q11EdgeS002G011082P06LogY ^ 2))) = N3.frac (13028845237639868431544588070277491187744939495799495236635030475780240596762718289867268411391073762030896567280206042596593575646703) (25363359157271474696811126563552551440140350770281184062249531851652887456584920633637682160495338767240467835992152028258878858959403626162207778364785927651328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (25363359157271474696811126563552551440140350770281184062249531851652887456584920633637682160495338767240467835992152028258878858959403626162207778364785927651328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12681679578635737348405563281776275720070175385140592031124765925826443728292460316818841080247669383620233917996076014129439429479701813081103889182392963825664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (13028845237639868431544588070277491187744939495799495236635030475780240596762718289867268411391073762030896567280206042596593575646703 : Int) * (12681679578635737348405563281776275720070175385140592031124765925826443728292460316818841080247669383620233917996076014129439429479701813081103889182392963825664 : Int) = (13028845237639868431544588070277491187744939495799495236635030475780240596762718289867268411391073762030896567280206042596593575646703 : Int) * 1 * 25363359157271474696811126563552551440140350770281184062249531851652887456584920633637682160495338767240467835992152028258878858959403626162207778364785927651328 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G011082P06LogY) * q11EdgeS002G011082P06LogP6) / ((1 : Rat) - (q11EdgeS002G011082P06LogY ^ 2)))) = N3.frac (13028845237639868431544588070277491187744939495799495236635030475780240596762718289867268411391073762030896567280206042596593575646703) (12681679578635737348405563281776275720070175385140592031124765925826443728292460316818841080247669383620233917996076014129439429479701813081103889182392963825664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G011082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G011082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G011082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G011082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((541074646057 : Int) * 1099511627776 - (1082149292113 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G011082P06LogUp - q11EdgeS002G011082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1082149292113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1082149292113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1082149292113 : Int) = (1 : Int) * 1099511627776 * (1082149292113 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G011082P06LogUp - q11EdgeS002G011082P06LogDown) / q11EdgeS002G011082P06LogDown) = N3.frac (1) (1082149292113) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2051731392844407652116098104295155865298940640305400929457048172957152167507358042401189037312711059497769829392775321406189628526310241265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12681679578635737348405563281776275720070175385140592031124765925826443728292460316818841080247669383620233917996076014129439429479701813081103889182392963825664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4882446637774758879136141863483866152227017523279127931983034881443180835392597221975253815895352712693790058428489265439834180349685198036224997335221291072880640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-32657321668075002583688619884392736042108252391301173724206964976588417552368699354804842736411679946482154257891458813331959706070877032 : Int) * 12681679578635737348405563281776275720070175385140592031124765925826443728292460316818841080247669383620233917996076014129439429479701813081103889182392963825664 - (13028845237639868431544588070277491187744939495799495236635030475780240596762718289867268411391073762030896567280206042596593575646703 : Int) * 2051731392844407652116098104295155865298940640305400929457048172957152167507358042401189037312711059497769829392775321406189628526310241265) * (4882446637774758879136141863483866152227017523279127931983034881443180835392597221975253815895352712693790058428489265439834180349685198036224997335221291072880640 : Int) = (-77713696311860854308009317948210903743715306289017025312472925047545673883918199138257681439311681350177337998951192207737215757146735557650606184191089676696687 : Int) * 2051731392844407652116098104295155865298940640305400929457048172957152167507358042401189037312711059497769829392775321406189628526310241265 * 12681679578635737348405563281776275720070175385140592031124765925826443728292460316818841080247669383620233917996076014129439429479701813081103889182392963825664 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G011082P06LogY * q11EdgeS002G011082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G011082P06LogY) * q11EdgeS002G011082P06LogP6) / ((1 : Rat) - (q11EdgeS002G011082P06LogY ^ 2))))) = N3.frac (-77713696311860854308009317948210903743715306289017025312472925047545673883918199138257681439311681350177337998951192207737215757146735557650606184191089676696687) (4882446637774758879136141863483866152227017523279127931983034881443180835392597221975253815895352712693790058428489265439834180349685198036224997335221291072880640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G011082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4882446637774758879136141863483866152227017523279127931983034881443180835392597221975253815895352712693790058428489265439834180349685198036224997335221291072880640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (465626395966983688272108255718599906180097343757546227644256103653257449664363596150899297322783728856448179095124174636825006518333930781958102925798539264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-77713696311860854308009317948210903743715306289017025312472925047545673883918199138257681439311681350177337998951192207737215757146735557650606184191089676696687 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 4882446637774758879136141863483866152227017523279127931983034881443180835392597221975253815895352712693790058428489265439834180349685198036224997335221291072880640) * (465626395966983688272108255718599906180097343757546227644256103653257449664363596150899297322783728856448179095124174636825006518333930781958102925798539264000000000000000000000 : Int) = (315336267938241751789660161183932395609471608732096233778039150352344250629702621701079933830545364038229624949881167567571090366785046392629370502201460820572871150452191339713 : Int) * 4882446637774758879136141863483866152227017523279127931983034881443180835392597221975253815895352712693790058428489265439834180349685198036224997335221291072880640 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G011082P06LogY * q11EdgeS002G011082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G011082P06LogY) * q11EdgeS002G011082P06LogP6) / ((1 : Rat) - (q11EdgeS002G011082P06LogY ^ 2))))) + ((q11EdgeS002G011082P06LogK : Rat) * L2.lo)) = N3.frac (315336267938241751789660161183932395609471608732096233778039150352344250629702621701079933830545364038229624949881167567571090366785046392629370502201460820572871150452191339713) (465626395966983688272108255718599906180097343757546227644256103653257449664363596150899297322783728856448179095124174636825006518333930781958102925798539264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2051731392844407652116098104295155865298940640305400929457048172957152167507358042401189037312711059497769829392775321406189628526310241265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12681679578635737348405563281776275720070175385140592031124765925826443728292460316818841080247669383620233917996076014129439429479701813081103889182392963825664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (4882446637774758879136141863483866152227017523279127931983034881443180835392597221975253815895352712693790058428489265439834180349685198036224997335221291072880640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-32657321668075002583688619884392736042108252391301173724206964976588417552368699354804842736411679946482154257891458813331959706070877032 : Int) * 12681679578635737348405563281776275720070175385140592031124765925826443728292460316818841080247669383620233917996076014129439429479701813081103889182392963825664 + (13028845237639868431544588070277491187744939495799495236635030475780240596762718289867268411391073762030896567280206042596593575646703 : Int) * 2051731392844407652116098104295155865298940640305400929457048172957152167507358042401189037312711059497769829392775321406189628526310241265) * (4882446637774758879136141863483866152227017523279127931983034881443180835392597221975253815895352712693790058428489265439834180349685198036224997335221291072880640 : Int) = (-77713696311860854308009307916000070761016613999684211198804710483942262118306866929284215088526421842884254801154515436610418993356378751891953384814036428735377 : Int) * 2051731392844407652116098104295155865298940640305400929457048172957152167507358042401189037312711059497769829392775321406189628526310241265 * 12681679578635737348405563281776275720070175385140592031124765925826443728292460316818841080247669383620233917996076014129439429479701813081103889182392963825664 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G011082P06LogY * q11EdgeS002G011082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G011082P06LogY) * q11EdgeS002G011082P06LogP6) / ((1 : Rat) - (q11EdgeS002G011082P06LogY ^ 2))))) = N3.frac (-77713696311860854308009307916000070761016613999684211198804710483942262118306866929284215088526421842884254801154515436610418993356378751891953384814036428735377) (4882446637774758879136141863483866152227017523279127931983034881443180835392597221975253815895352712693790058428489265439834180349685198036224997335221291072880640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4882446637774758879136141863483866152227017523279127931983034881443180835392597221975253815895352712693790058428489265439834180349685198036224997335221291072880640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1082149292113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4882446637774758879136141863483866152227017523279127931983034881443180835392597221975253815895352712693790058428489265439834180349685198036224997335221291072880640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-77713696311860854308009307916000070761016613999684211198804710483942262118306866929284215088526421842884254801154515436610418993356378751891953384814036428735377 : Int) * 1082149292113 + (1 : Int) * 4882446637774758879136141863483866152227017523279127931983034881443180835392597221975253815895352712693790058428489265439834180349685198036224997335221291072880640) * (4882446637774758879136141863483866152227017523279127931983034881443180835392597221975253815895352712693790058428489265439834180349685198036224997335221291072880640 : Int) = (-77713696307349049260998359163446708045842064714471267166263528304519017349258536602889531373210869470777084125626614456295554586769256480406569109981117557982097 : Int) * 4882446637774758879136141863483866152227017523279127931983034881443180835392597221975253815895352712693790058428489265439834180349685198036224997335221291072880640 * 1082149292113 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G011082P06LogY * q11EdgeS002G011082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G011082P06LogY) * q11EdgeS002G011082P06LogP6) / ((1 : Rat) - (q11EdgeS002G011082P06LogY ^ 2))))) + ((q11EdgeS002G011082P06LogUp - q11EdgeS002G011082P06LogDown) / q11EdgeS002G011082P06LogDown)) = N3.frac (-77713696307349049260998359163446708045842064714471267166263528304519017349258536602889531373210869470777084125626614456295554586769256480406569109981117557982097) (4882446637774758879136141863483866152227017523279127931983034881443180835392597221975253815895352712693790058428489265439834180349685198036224997335221291072880640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G011082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4882446637774758879136141863483866152227017523279127931983034881443180835392597221975253815895352712693790058428489265439834180349685198036224997335221291072880640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (465626395966983688272108255718599906180097343757546227644256103653257449664363596150899297322783728856448179095124174636825006518333930781958102925798539264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-77713696307349049260998359163446708045842064714471267166263528304519017349258536602889531373210869470777084125626614456295554586769256480406569109981117557982097 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 4882446637774758879136141863483866152227017523279127931983034881443180835392597221975253815895352712693790058428489265439834180349685198036224997335221291072880640) * (465626395966983688272108255718599906180097343757546227644256103653257449664363596150899297322783728856448179095124174636825006518333930781958102925798539264000000000000000000000 : Int) = (315336267938672031049522432056290618053720703069371703014263936563959411044078184122574544702956463386429040890091503343340843940088838234392282418415417397564030112447814097727 : Int) * 4882446637774758879136141863483866152227017523279127931983034881443180835392597221975253815895352712693790058428489265439834180349685198036224997335221291072880640 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G011082P06LogY * q11EdgeS002G011082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G011082P06LogY) * q11EdgeS002G011082P06LogP6) / ((1 : Rat) - (q11EdgeS002G011082P06LogY ^ 2))))) + ((q11EdgeS002G011082P06LogUp - q11EdgeS002G011082P06LogDown) / q11EdgeS002G011082P06LogDown)) + ((q11EdgeS002G011082P06LogK : Rat) * L2.hi)) = N3.frac (315336267938672031049522432056290618053720703069371703014263936563959411044078184122574544702956463386429040890091503343340843940088838234392282418415417397564030112447814097727) (465626395966983688272108255718599906180097343757546227644256103653257449664363596150899297322783728856448179095124174636825006518333930781958102925798539264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (465626395966983688272108255718599906180097343757546227644256103653257449664363596150899297322783728856448179095124174636825006518333930781958102925798539264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (744622504782 : Int) * 465626395966983688272108255718599906180097343757546227644256103653257449664363596150899297322783728856448179095124174636825006518333930781958102925798539264000000000000000000000 ≤ (315336267938241751789660161183932395609471608732096233778039150352344250629702621701079933830545364038229624949881167567571090366785046392629370502201460820572871150452191339713 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34331015141078028159202147375038414955541755349709347981647964799536431509411328778337225521971992115531808594476510287730698694141474352655784036711467011598698394050822668288 rfl
  have hInt115 : (315336267938241751789660161183932395609471608732096233778039150352344250629702621701079933830545364038229624949881167567571090366785046392629370502201460820572871150452191339713 : Int) * 1099511627776 < ((744622504782 : Int)+1) * 465626395966983688272108255718599906180097343757546227644256103653257449664363596150899297322783728856448179095124174636825006518333930781958102925798539264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 431295380825905660112906108343561491224555588407836879662608138853721018154952267372562071800811736740916370500647664349094307824192456429302318889087072252401301605949177331711 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G011082P06LogY * q11EdgeS002G011082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G011082P06LogY) * q11EdgeS002G011082P06LogP6) / ((1 : Rat) - (q11EdgeS002G011082P06LogY ^ 2))))) + ((q11EdgeS002G011082P06LogK : Rat) * L2.lo))) = N3.frac (744622504782) 1099511627776 := root129_rdn_cert (744622504782 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (465626395966983688272108255718599906180097343757546227644256103653257449664363596150899297322783728856448179095124174636825006518333930781958102925798539264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((744622504784 : Int)-1) * 465626395966983688272108255718599906180097343757546227644256103653257449664363596150899297322783728856448179095124174636825006518333930781958102925798539264000000000000000000000 < (315336267938672031049522432056290618053720703069371703014263936563959411044078184122574544702956463386429040890091503343340843940088838234392282418415417397564030112447814097727 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41801668583512288321514575110657633566979544427889272907977286435712290498083543763873222387580698332231410135481826420550398265615842032812404167843186412176398444854511665151 rfl
  have hInt119 : (315336267938672031049522432056290618053720703069371703014263936563959411044078184122574544702956463386429040890091503343340843940088838234392282418415417397564030112447814097727 : Int) * 1099511627776 ≤ (744622504784 : Int) * 465626395966983688272108255718599906180097343757546227644256103653257449664363596150899297322783728856448179095124174636825006518333930781958102925798539264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 423824727383471399950593680607942272613117799329656954736278817217545159166280052387026074935203030524216768959642348216274608252718088749145698757955352851823601555145488334848 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G011082P06LogY * q11EdgeS002G011082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G011082P06LogY) * q11EdgeS002G011082P06LogP6) / ((1 : Rat) - (q11EdgeS002G011082P06LogY ^ 2))))) + ((q11EdgeS002G011082P06LogUp - q11EdgeS002G011082P06LogDown) / q11EdgeS002G011082P06LogDown)) + ((q11EdgeS002G011082P06LogK : Rat) * L2.hi))) = N3.frac (744622504784) 1099511627776 := root129_rup_cert (744622504784 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G011082P06LogPositive.lo = N3.frac (372311252391) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G011082P06LogPositive.hi = N3.frac (46538906549) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (744622504782 : Int) * 549755813888 = (372311252391 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G011082P06LogY * q11EdgeS002G011082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G011082P06LogY) * q11EdgeS002G011082P06LogP6) / ((1 : Rat) - (q11EdgeS002G011082P06LogY ^ 2))))) + ((q11EdgeS002G011082P06LogK : Rat) * L2.lo))) = q11EdgeS002G011082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (744622504784 : Int) * 68719476736 = (46538906549 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G011082P06LogY * q11EdgeS002G011082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G011082P06LogY) * q11EdgeS002G011082P06LogP6) / ((1 : Rat) - (q11EdgeS002G011082P06LogY ^ 2))))) + ((q11EdgeS002G011082P06LogUp - q11EdgeS002G011082P06LogDown) / q11EdgeS002G011082P06LogDown)) + ((q11EdgeS002G011082P06LogK : Rat) * L2.hi))) = q11EdgeS002G011082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G011082P06LogValue : QI := ⟨((372311252391 : Rat) / 549755813888), ((46538906549 : Rat) / 68719476736)⟩
theorem q11EdgeS002G011082P06LogValue_exact : logI q11EdgeS002G011082P06LogArgument = q11EdgeS002G011082P06LogValue := by
  refine q11LogI082_exact q11EdgeS002G011082P06LogArgument q11EdgeS002G011082P06LogK q11EdgeS002G011082P06LogPositive q11EdgeS002G011082P06LogValue q11EdgeS002G011082P06LogK_exact q11EdgeS002G011082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P06LogArgument = N3.frac (12133298496984149324356075397955122018721) (6163984432618298222817103491618025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6163984432618298222817103491618025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6163984432618298222817103491618024999999 rfl
  have hInt7 : (0 : Int) * 6163984432618298222817103491618025000000 < (12133298496984149324356075397955122018721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12133298496984149324356075397955122018720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G011082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G011082P06LogPositive.lo = N3.frac (372311252391) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G011082P06LogPositive.hi = N3.frac (46538906549) (68719476736) := rfl
  have hBridge11 : q11EdgeS002G011082P06LogValue.lo = N3.frac (372311252391) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G011082P06LogValue.hi = N3.frac (46538906549) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (372311252391 : Int) * 549755813888 = (372311252391 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G011082P06LogPositive.lo = q11EdgeS002G011082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (46538906549 : Int) * 68719476736 = (46538906549 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS002G011082P06LogPositive.hi = q11EdgeS002G011082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G011082P06AtanMagnitude : Rat := ((36476989747255644187 : Rat) / 4192075431250000000)
def q11EdgeS002G011082P06AtanReduced : Rat := ((4192075431250000000 : Rat) / 36476989747255644187)
def q11EdgeS002G011082P06AtanRatio : Rat := ((4192075431250000000 : Rat) / 36476989747255644187)
def q11EdgeS002G011082P06AtanDown : Rat := ((126360089281 : Rat) / 1099511627776)
def q11EdgeS002G011082P06AtanUp : Rat := ((63180044641 : Rat) / 549755813888)
def q11EdgeS002G011082P06AtanIndex : Nat := 0
theorem q11EdgeS002G011082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G011082P06AtanArgument = q11EdgeS002G011082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS002G011082P06AtanArgument = N3.frac (36476989747255644187) (4192075431250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4192075431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4192075431249999999 rfl
  have hInt5 : (0 : Int) * 4192075431250000000 ≤ (36476989747255644187 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36476989747255644187 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G011082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G011082P06AtanMagnitude = N3.frac (36476989747255644187) (4192075431250000000) := rfl
  have hInt8 : (4192075431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4192075431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (36476989747255644187 : Int) * 4192075431250000000 = (36476989747255644187 : Int) * 4192075431250000000 := rfl
  have hBridge11 : q11EdgeS002G011082P06AtanArgument = q11EdgeS002G011082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G011082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS002G011082P06AtanMagnitude = q11EdgeS002G011082P06AtanReduced := by
  have hBridge1 : q11EdgeS002G011082P06AtanMagnitude = N3.frac (36476989747255644187) (4192075431250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4192075431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4192075431249999999 rfl
  have hInt5 : (1 : Int) * 4192075431250000000 < (36476989747255644187 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32284914316005644186 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G011082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4192075431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (36476989747255644187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (36476989747255644187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4192075431250000000 * (36476989747255644187 : Int) = (4192075431250000000 : Int) * 1 * (36476989747255644187 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G011082P06AtanMagnitude) = N3.frac (4192075431250000000) (36476989747255644187) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G011082P06AtanReduced = N3.frac (4192075431250000000) (36476989747255644187) := rfl
  have hInt14 : (36476989747255644187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (36476989747255644187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4192075431250000000 : Int) * 36476989747255644187 = (4192075431250000000 : Int) * 36476989747255644187 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G011082P06AtanMagnitude) = q11EdgeS002G011082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G011082P06AtanIndex_exact : atIdx q11EdgeS002G011082P06AtanReduced = q11EdgeS002G011082P06AtanIndex := by
  have hBridge1 : q11EdgeS002G011082P06AtanReduced = N3.frac (4192075431250000000) (36476989747255644187) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (36476989747255644187 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36476989747255644186 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (4192075431250000000 : Int) * 8 < (1 : Int) * 36476989747255644187 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2940386297255644186 rfl
  have hBridge13 : q11EdgeS002G011082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G011082P06AtanIndex]
theorem q11EdgeS002G011082P06AtanRatio_exact : (q11EdgeS002G011082P06AtanReduced - (q11EdgeS002G011082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS002G011082P06AtanReduced * ((q11EdgeS002G011082P06AtanIndex : Rat) / 4)) = q11EdgeS002G011082P06AtanRatio := by
  have hBridge1 : q11EdgeS002G011082P06AtanReduced = N3.frac (4192075431250000000) (36476989747255644187) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G011082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G011082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G011082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G011082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (36476989747255644187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36476989747255644187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4192075431250000000 : Int) * 1 - (0 : Int) * 36476989747255644187) * (36476989747255644187 : Int) = (4192075431250000000 : Int) * 36476989747255644187 * 1 := rfl
  have hBridge16 : (q11EdgeS002G011082P06AtanReduced - ((q11EdgeS002G011082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (4192075431250000000) (36476989747255644187) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (36476989747255644187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4192075431250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 36476989747255644187 * 1 := rfl
  have hBridge22 : (q11EdgeS002G011082P06AtanReduced * ((q11EdgeS002G011082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G011082P06AtanReduced * ((q11EdgeS002G011082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (36476989747255644187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36476989747255644187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (4192075431250000000 : Int) * 1 * (36476989747255644187 : Int) = (4192075431250000000 : Int) * 36476989747255644187 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G011082P06AtanReduced - ((q11EdgeS002G011082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G011082P06AtanReduced * ((q11EdgeS002G011082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4192075431250000000) (36476989747255644187) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G011082P06AtanRatio = N3.frac (4192075431250000000) (36476989747255644187) := rfl
  have hInt35 : (36476989747255644187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (36476989747255644187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (4192075431250000000 : Int) * 36476989747255644187 = (4192075431250000000 : Int) * 36476989747255644187 := rfl
  have hBridge38 : ((q11EdgeS002G011082P06AtanReduced - ((q11EdgeS002G011082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G011082P06AtanReduced * ((q11EdgeS002G011082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G011082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G011082P06AtanDown_exact : rdn q11EdgeS002G011082P06AtanRatio = q11EdgeS002G011082P06AtanDown := by
  have hBridge1 : q11EdgeS002G011082P06AtanRatio = N3.frac (4192075431250000000) (36476989747255644187) := rfl
  have hInt2 : 0 < (36476989747255644187 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (126360089281 : Int) * 36476989747255644187 ≤ (4192075431250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8119854199511340453 rfl
  have hInt4 : (4192075431250000000 : Int) * 1099511627776 < ((126360089281 : Int)+1) * 36476989747255644187 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28357135547744303733 rfl
  have hBridge5 : (rdn q11EdgeS002G011082P06AtanRatio) = N3.frac (126360089281) 1099511627776 := root129_rdn_cert (126360089281 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G011082P06AtanDown = N3.frac (126360089281) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (126360089281 : Int) * 1099511627776 = (126360089281 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G011082P06AtanRatio) = q11EdgeS002G011082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G011082P06AtanUp_exact : rup q11EdgeS002G011082P06AtanRatio = q11EdgeS002G011082P06AtanUp := by
  have hBridge1 : q11EdgeS002G011082P06AtanRatio = N3.frac (4192075431250000000) (36476989747255644187) := rfl
  have hInt2 : 0 < (36476989747255644187 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((126360089282 : Int)-1) * 36476989747255644187 < (4192075431250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8119854199511340452 rfl
  have hInt4 : (4192075431250000000 : Int) * 1099511627776 ≤ (126360089282 : Int) * 36476989747255644187 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28357135547744303734 rfl
  have hBridge5 : (rup q11EdgeS002G011082P06AtanRatio) = N3.frac (126360089282) 1099511627776 := root129_rup_cert (126360089282 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G011082P06AtanUp = N3.frac (63180044641) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (126360089282 : Int) * 549755813888 = (63180044641 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G011082P06AtanRatio) = q11EdgeS002G011082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G011082P06AtanH0 : Rat := ((8908413756889478019904722810595719644406320303235005142573114251294652550208283207632172953326331541652983947682828066003013 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G011082P06AtanH1 : Rat := ((2447697350015406746766944204558488584375102417751749375868781382417653877102049414473502256159970107 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G011082P06AtanH2 : Rat := ((1212991265628154587495374963744746155795087258600719225739234270182055149893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G011082P06AtanH3 : Rat := ((143218410549912324293335013101584931067415220294975 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G011082P06AtanH4 : Rat := ((13154482166293000301895287 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G011082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G011082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G011082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G011082P06AtanP1 : Rat := ((15966872163102291096961 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G011082P06AtanP2 : Rat := ((254941006672850836306189113061803484703435521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G011082P06AtanP3 : Rat := ((4070610462678017461301468226863056088136288462559628726208422551681 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G011082P06AtanP4 : Rat := ((64994916883366574644410600938385938618416688418161734081018763176853534429131860204541441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G011082P06AtanP5 : Rat := ((1037765529128172879759389833880273970354308815072646551385309584103453533338451416237486099378043928833873660801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G011082P06AtanP6 : Rat := ((16569869538863743387244581078288379071911345454055712086578781792205176505164241325083924577106677681083099579421254336861219115925761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G011082P06AtanH6_exact : hsum (-q11EdgeS002G011082P06AtanDown ^ 2) 6 0 = q11EdgeS002G011082P06AtanH6 := by
  have hBridge1 : q11EdgeS002G011082P06AtanDown = N3.frac (126360089281) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126360089281 : Int) * (126360089281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15966872163102291096961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082P06AtanDown * q11EdgeS002G011082P06AtanDown) = N3.frac (15966872163102291096961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P06AtanDown ^ 2) = (q11EdgeS002G011082P06AtanDown * q11EdgeS002G011082P06AtanDown) := pow_two q11EdgeS002G011082P06AtanDown
  have hBridge8 : (q11EdgeS002G011082P06AtanDown ^ 2) = N3.frac (15966872163102291096961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P06AtanDown ^ 2)) = N3.frac (-15966872163102291096961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15966872163102291096961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G011082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G011082P06AtanH5_exact : hsum (-q11EdgeS002G011082P06AtanDown ^ 2) 5 1 = q11EdgeS002G011082P06AtanH5 := by
  have hBridge1 : q11EdgeS002G011082P06AtanDown = N3.frac (126360089281) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126360089281 : Int) * (126360089281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15966872163102291096961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082P06AtanDown * q11EdgeS002G011082P06AtanDown) = N3.frac (15966872163102291096961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P06AtanDown ^ 2) = (q11EdgeS002G011082P06AtanDown * q11EdgeS002G011082P06AtanDown) := pow_two q11EdgeS002G011082P06AtanDown
  have hBridge8 : (q11EdgeS002G011082P06AtanDown ^ 2) = N3.frac (15966872163102291096961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P06AtanDown ^ 2)) = N3.frac (-15966872163102291096961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15966872163102291096961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-15966872163102291096961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G011082P06AtanDown ^ 2)) * q11EdgeS002G011082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G011082P06AtanDown ^ 2)) * q11EdgeS002G011082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G011082P06AtanDown ^ 2)) * q11EdgeS002G011082P06AtanH6)) = q11EdgeS002G011082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082P06AtanDown ^ 2) 5 0 q11EdgeS002G011082P06AtanH6 q11EdgeS002G011082P06AtanH5 q11EdgeS002G011082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4bab39468c13055a : q11EdgeS002G011082P06AtanH4 = N3.frac (13154482166293000301895287) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G011082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P06AtanH4_exact : hsum (-q11EdgeS002G011082P06AtanDown ^ 2) 4 2 = q11EdgeS002G011082P06AtanH4 := by
  have hBridge1 : q11EdgeS002G011082P06AtanDown = N3.frac (126360089281) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126360089281 : Int) * (126360089281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15966872163102291096961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082P06AtanDown * q11EdgeS002G011082P06AtanDown) = N3.frac (15966872163102291096961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P06AtanDown ^ 2) = (q11EdgeS002G011082P06AtanDown * q11EdgeS002G011082P06AtanDown) := pow_two q11EdgeS002G011082P06AtanDown
  have hBridge8 : (q11EdgeS002G011082P06AtanDown ^ 2) = N3.frac (15966872163102291096961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P06AtanDown ^ 2)) = N3.frac (-15966872163102291096961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15966872163102291096961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P06AtanH4 = N3.frac (13154482166293000301895287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4bab39468c13055a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15966872163102291096961 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-15966872163102291096961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G011082P06AtanDown ^ 2)) * q11EdgeS002G011082P06AtanH5) = N3.frac (-15966872163102291096961) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-15966872163102291096961 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13154482166293000301895287 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G011082P06AtanDown ^ 2)) * q11EdgeS002G011082P06AtanH5)) = N3.frac (13154482166293000301895287) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13154482166293000301895287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13154482166293000301895287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G011082P06AtanDown ^ 2)) * q11EdgeS002G011082P06AtanH5)) = q11EdgeS002G011082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082P06AtanDown ^ 2) 4 1 q11EdgeS002G011082P06AtanH5 q11EdgeS002G011082P06AtanH4 q11EdgeS002G011082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_dd139bca0ca3f385 : q11EdgeS002G011082P06AtanH3 = N3.frac (143218410549912324293335013101584931067415220294975) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G011082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P06AtanH3_exact : hsum (-q11EdgeS002G011082P06AtanDown ^ 2) 3 3 = q11EdgeS002G011082P06AtanH3 := by
  have hBridge1 : q11EdgeS002G011082P06AtanDown = N3.frac (126360089281) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126360089281 : Int) * (126360089281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15966872163102291096961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082P06AtanDown * q11EdgeS002G011082P06AtanDown) = N3.frac (15966872163102291096961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P06AtanDown ^ 2) = (q11EdgeS002G011082P06AtanDown * q11EdgeS002G011082P06AtanDown) := pow_two q11EdgeS002G011082P06AtanDown
  have hBridge8 : (q11EdgeS002G011082P06AtanDown ^ 2) = N3.frac (15966872163102291096961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P06AtanDown ^ 2)) = N3.frac (-15966872163102291096961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15966872163102291096961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P06AtanH3 = N3.frac (143218410549912324293335013101584931067415220294975) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dd139bca0ca3f385
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082P06AtanH4 = N3.frac (13154482166293000301895287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4bab39468c13055a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-15966872163102291096961 : Int) * (13154482166293000301895287 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-210035935121009229832826476761012554074585922807 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082P06AtanDown ^ 2)) * q11EdgeS002G011082P06AtanH4) = N3.frac (-210035935121009229832826476761012554074585922807) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-210035935121009229832826476761012554074585922807 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143218410549912324293335013101584931067415220294975 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G011082P06AtanDown ^ 2)) * q11EdgeS002G011082P06AtanH4)) = N3.frac (143218410549912324293335013101584931067415220294975) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143218410549912324293335013101584931067415220294975 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143218410549912324293335013101584931067415220294975 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G011082P06AtanDown ^ 2)) * q11EdgeS002G011082P06AtanH4)) = q11EdgeS002G011082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082P06AtanDown ^ 2) 3 2 q11EdgeS002G011082P06AtanH4 q11EdgeS002G011082P06AtanH3 q11EdgeS002G011082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ef4ba065195d11c0 : q11EdgeS002G011082P06AtanH2 = N3.frac (1212991265628154587495374963744746155795087258600719225739234270182055149893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G011082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P06AtanH2_exact : hsum (-q11EdgeS002G011082P06AtanDown ^ 2) 2 4 = q11EdgeS002G011082P06AtanH2 := by
  have hBridge1 : q11EdgeS002G011082P06AtanDown = N3.frac (126360089281) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126360089281 : Int) * (126360089281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15966872163102291096961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082P06AtanDown * q11EdgeS002G011082P06AtanDown) = N3.frac (15966872163102291096961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P06AtanDown ^ 2) = (q11EdgeS002G011082P06AtanDown * q11EdgeS002G011082P06AtanDown) := pow_two q11EdgeS002G011082P06AtanDown
  have hBridge8 : (q11EdgeS002G011082P06AtanDown ^ 2) = N3.frac (15966872163102291096961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P06AtanDown ^ 2)) = N3.frac (-15966872163102291096961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15966872163102291096961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P06AtanH2 = N3.frac (1212991265628154587495374963744746155795087258600719225739234270182055149893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ef4ba065195d11c0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082P06AtanH3 = N3.frac (143218410549912324293335013101584931067415220294975) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dd139bca0ca3f385
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-15966872163102291096961 : Int) * (143218410549912324293335013101584931067415220294975 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2286750052653150581170040854019275134671816386816942447807765462746070975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082P06AtanDown ^ 2)) * q11EdgeS002G011082P06AtanH3) = N3.frac (-2286750052653150581170040854019275134671816386816942447807765462746070975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2286750052653150581170040854019275134671816386816942447807765462746070975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1212991265628154587495374963744746155795087258600719225739234270182055149893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G011082P06AtanDown ^ 2)) * q11EdgeS002G011082P06AtanH3)) = N3.frac (1212991265628154587495374963744746155795087258600719225739234270182055149893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1212991265628154587495374963744746155795087258600719225739234270182055149893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1212991265628154587495374963744746155795087258600719225739234270182055149893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G011082P06AtanDown ^ 2)) * q11EdgeS002G011082P06AtanH3)) = q11EdgeS002G011082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082P06AtanDown ^ 2) 2 3 q11EdgeS002G011082P06AtanH3 q11EdgeS002G011082P06AtanH2 q11EdgeS002G011082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_250929d27c2121e9 : q11EdgeS002G011082P06AtanH1 = N3.frac (2447697350015406746766944204558488584375102417751749375868781382417653877102049414473502256159970107) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G011082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P06AtanH1_exact : hsum (-q11EdgeS002G011082P06AtanDown ^ 2) 1 5 = q11EdgeS002G011082P06AtanH1 := by
  have hBridge1 : q11EdgeS002G011082P06AtanDown = N3.frac (126360089281) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126360089281 : Int) * (126360089281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15966872163102291096961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082P06AtanDown * q11EdgeS002G011082P06AtanDown) = N3.frac (15966872163102291096961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P06AtanDown ^ 2) = (q11EdgeS002G011082P06AtanDown * q11EdgeS002G011082P06AtanDown) := pow_two q11EdgeS002G011082P06AtanDown
  have hBridge8 : (q11EdgeS002G011082P06AtanDown ^ 2) = N3.frac (15966872163102291096961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P06AtanDown ^ 2)) = N3.frac (-15966872163102291096961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15966872163102291096961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P06AtanH1 = N3.frac (2447697350015406746766944204558488584375102417751749375868781382417653877102049414473502256159970107) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_250929d27c2121e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082P06AtanH2 = N3.frac (1212991265628154587495374963744746155795087258600719225739234270182055149893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ef4ba065195d11c0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-15966872163102291096961 : Int) * (1212991265628154587495374963744746155795087258600719225739234270182055149893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-19367676473244398399305866067344107991021305570184573420051674617009906174590420803018954251775173 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082P06AtanDown ^ 2)) * q11EdgeS002G011082P06AtanH2) = N3.frac (-19367676473244398399305866067344107991021305570184573420051674617009906174590420803018954251775173) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-19367676473244398399305866067344107991021305570184573420051674617009906174590420803018954251775173 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2447697350015406746766944204558488584375102417751749375868781382417653877102049414473502256159970107 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G011082P06AtanDown ^ 2)) * q11EdgeS002G011082P06AtanH2)) = N3.frac (2447697350015406746766944204558488584375102417751749375868781382417653877102049414473502256159970107) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2447697350015406746766944204558488584375102417751749375868781382417653877102049414473502256159970107 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2447697350015406746766944204558488584375102417751749375868781382417653877102049414473502256159970107 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G011082P06AtanDown ^ 2)) * q11EdgeS002G011082P06AtanH2)) = q11EdgeS002G011082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082P06AtanDown ^ 2) 1 4 q11EdgeS002G011082P06AtanH2 q11EdgeS002G011082P06AtanH1 q11EdgeS002G011082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b7db85328d33cff0 : q11EdgeS002G011082P06AtanH0 = N3.frac (8908413756889478019904722810595719644406320303235005142573114251294652550208283207632172953326331541652983947682828066003013) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G011082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P06AtanH0_exact : hsum (-q11EdgeS002G011082P06AtanDown ^ 2) 0 6 = q11EdgeS002G011082P06AtanH0 := by
  have hBridge1 : q11EdgeS002G011082P06AtanDown = N3.frac (126360089281) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126360089281 : Int) * (126360089281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15966872163102291096961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082P06AtanDown * q11EdgeS002G011082P06AtanDown) = N3.frac (15966872163102291096961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P06AtanDown ^ 2) = (q11EdgeS002G011082P06AtanDown * q11EdgeS002G011082P06AtanDown) := pow_two q11EdgeS002G011082P06AtanDown
  have hBridge8 : (q11EdgeS002G011082P06AtanDown ^ 2) = N3.frac (15966872163102291096961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P06AtanDown ^ 2)) = N3.frac (-15966872163102291096961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15966872163102291096961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P06AtanH0 = N3.frac (8908413756889478019904722810595719644406320303235005142573114251294652550208283207632172953326331541652983947682828066003013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b7db85328d33cff0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082P06AtanH1 = N3.frac (2447697350015406746766944204558488584375102417751749375868781382417653877102049414473502256159970107) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_250929d27c2121e9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-15966872163102291096961 : Int) * (2447697350015406746766944204558488584375102417751749375868781382417653877102049414473502256159970107 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-39082070681660243253037120394716500146110268918254329385120419118691460080071531759548195789346044272420543202741998544827 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082P06AtanDown ^ 2)) * q11EdgeS002G011082P06AtanH1) = N3.frac (-39082070681660243253037120394716500146110268918254329385120419118691460080071531759548195789346044272420543202741998544827) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-39082070681660243253037120394716500146110268918254329385120419118691460080071531759548195789346044272420543202741998544827 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8908413756889478019904722810595719644406320303235005142573114251294652550208283207632172953326331541652983947682828066003013 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G011082P06AtanDown ^ 2)) * q11EdgeS002G011082P06AtanH1)) = N3.frac (8908413756889478019904722810595719644406320303235005142573114251294652550208283207632172953326331541652983947682828066003013) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8908413756889478019904722810595719644406320303235005142573114251294652550208283207632172953326331541652983947682828066003013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8908413756889478019904722810595719644406320303235005142573114251294652550208283207632172953326331541652983947682828066003013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G011082P06AtanDown ^ 2)) * q11EdgeS002G011082P06AtanH1)) = q11EdgeS002G011082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082P06AtanDown ^ 2) 0 5 q11EdgeS002G011082P06AtanH1 q11EdgeS002G011082P06AtanH0 q11EdgeS002G011082P06AtanH1_exact hBridge33
theorem q11EdgeS002G011082P06AtanP0_exact : (q11EdgeS002G011082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G011082P06AtanP0 := by
  have hBridge1 : q11EdgeS002G011082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G011082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c6458a0c34700fcc : q11EdgeS002G011082P06AtanP1 = N3.frac (15966872163102291096961) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G011082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P06AtanP1_exact : (q11EdgeS002G011082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G011082P06AtanP1 := by
  have hBridge1 : q11EdgeS002G011082P06AtanP1 = N3.frac (15966872163102291096961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c6458a0c34700fcc
  have hBridge2 : q11EdgeS002G011082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G011082P06AtanDown = N3.frac (126360089281) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (126360089281 : Int) * (126360089281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15966872163102291096961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G011082P06AtanDown * q11EdgeS002G011082P06AtanDown) = N3.frac (15966872163102291096961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P06AtanDown ^ 2) = (q11EdgeS002G011082P06AtanDown * q11EdgeS002G011082P06AtanDown) := pow_two q11EdgeS002G011082P06AtanDown
  have hBridge10 : (q11EdgeS002G011082P06AtanDown ^ 2) = N3.frac (15966872163102291096961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15966872163102291096961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15966872163102291096961 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P06AtanP0 * (q11EdgeS002G011082P06AtanDown ^ 2)) = N3.frac (15966872163102291096961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15966872163102291096961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (15966872163102291096961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082P06AtanP0 * (q11EdgeS002G011082P06AtanDown ^ 2)) = q11EdgeS002G011082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P06AtanDown ^ 2) 0 q11EdgeS002G011082P06AtanP0 q11EdgeS002G011082P06AtanP1 q11EdgeS002G011082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_797498ca6b64599d : q11EdgeS002G011082P06AtanP2 = N3.frac (254941006672850836306189113061803484703435521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G011082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P06AtanP2_exact : (q11EdgeS002G011082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G011082P06AtanP2 := by
  have hBridge1 : q11EdgeS002G011082P06AtanP2 = N3.frac (254941006672850836306189113061803484703435521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_797498ca6b64599d
  have hBridge2 : q11EdgeS002G011082P06AtanP1 = N3.frac (15966872163102291096961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c6458a0c34700fcc
  have hBridge3 : q11EdgeS002G011082P06AtanDown = N3.frac (126360089281) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (126360089281 : Int) * (126360089281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15966872163102291096961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G011082P06AtanDown * q11EdgeS002G011082P06AtanDown) = N3.frac (15966872163102291096961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P06AtanDown ^ 2) = (q11EdgeS002G011082P06AtanDown * q11EdgeS002G011082P06AtanDown) := pow_two q11EdgeS002G011082P06AtanDown
  have hBridge10 : (q11EdgeS002G011082P06AtanDown ^ 2) = N3.frac (15966872163102291096961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15966872163102291096961 : Int) * (15966872163102291096961 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (254941006672850836306189113061803484703435521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P06AtanP1 * (q11EdgeS002G011082P06AtanDown ^ 2)) = N3.frac (254941006672850836306189113061803484703435521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (254941006672850836306189113061803484703435521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (254941006672850836306189113061803484703435521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082P06AtanP1 * (q11EdgeS002G011082P06AtanDown ^ 2)) = q11EdgeS002G011082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P06AtanDown ^ 2) 1 q11EdgeS002G011082P06AtanP1 q11EdgeS002G011082P06AtanP2 q11EdgeS002G011082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_46a149dc47b9c70c : q11EdgeS002G011082P06AtanP3 = N3.frac (4070610462678017461301468226863056088136288462559628726208422551681) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G011082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P06AtanP3_exact : (q11EdgeS002G011082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G011082P06AtanP3 := by
  have hBridge1 : q11EdgeS002G011082P06AtanP3 = N3.frac (4070610462678017461301468226863056088136288462559628726208422551681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_46a149dc47b9c70c
  have hBridge2 : q11EdgeS002G011082P06AtanP2 = N3.frac (254941006672850836306189113061803484703435521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_797498ca6b64599d
  have hBridge3 : q11EdgeS002G011082P06AtanDown = N3.frac (126360089281) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (126360089281 : Int) * (126360089281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15966872163102291096961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G011082P06AtanDown * q11EdgeS002G011082P06AtanDown) = N3.frac (15966872163102291096961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P06AtanDown ^ 2) = (q11EdgeS002G011082P06AtanDown * q11EdgeS002G011082P06AtanDown) := pow_two q11EdgeS002G011082P06AtanDown
  have hBridge10 : (q11EdgeS002G011082P06AtanDown ^ 2) = N3.frac (15966872163102291096961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (254941006672850836306189113061803484703435521 : Int) * (15966872163102291096961 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4070610462678017461301468226863056088136288462559628726208422551681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P06AtanP2 * (q11EdgeS002G011082P06AtanDown ^ 2)) = N3.frac (4070610462678017461301468226863056088136288462559628726208422551681) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4070610462678017461301468226863056088136288462559628726208422551681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4070610462678017461301468226863056088136288462559628726208422551681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082P06AtanP2 * (q11EdgeS002G011082P06AtanDown ^ 2)) = q11EdgeS002G011082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P06AtanDown ^ 2) 2 q11EdgeS002G011082P06AtanP2 q11EdgeS002G011082P06AtanP3 q11EdgeS002G011082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_67fba827cb396851 : q11EdgeS002G011082P06AtanP4 = N3.frac (64994916883366574644410600938385938618416688418161734081018763176853534429131860204541441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G011082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P06AtanP4_exact : (q11EdgeS002G011082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G011082P06AtanP4 := by
  have hBridge1 : q11EdgeS002G011082P06AtanP4 = N3.frac (64994916883366574644410600938385938618416688418161734081018763176853534429131860204541441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_67fba827cb396851
  have hBridge2 : q11EdgeS002G011082P06AtanP3 = N3.frac (4070610462678017461301468226863056088136288462559628726208422551681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_46a149dc47b9c70c
  have hBridge3 : q11EdgeS002G011082P06AtanDown = N3.frac (126360089281) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (126360089281 : Int) * (126360089281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15966872163102291096961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G011082P06AtanDown * q11EdgeS002G011082P06AtanDown) = N3.frac (15966872163102291096961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P06AtanDown ^ 2) = (q11EdgeS002G011082P06AtanDown * q11EdgeS002G011082P06AtanDown) := pow_two q11EdgeS002G011082P06AtanDown
  have hBridge10 : (q11EdgeS002G011082P06AtanDown ^ 2) = N3.frac (15966872163102291096961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4070610462678017461301468226863056088136288462559628726208422551681 : Int) * (15966872163102291096961 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (64994916883366574644410600938385938618416688418161734081018763176853534429131860204541441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P06AtanP3 * (q11EdgeS002G011082P06AtanDown ^ 2)) = N3.frac (64994916883366574644410600938385938618416688418161734081018763176853534429131860204541441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (64994916883366574644410600938385938618416688418161734081018763176853534429131860204541441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (64994916883366574644410600938385938618416688418161734081018763176853534429131860204541441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082P06AtanP3 * (q11EdgeS002G011082P06AtanDown ^ 2)) = q11EdgeS002G011082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P06AtanDown ^ 2) 3 q11EdgeS002G011082P06AtanP3 q11EdgeS002G011082P06AtanP4 q11EdgeS002G011082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e8141f74cfcee53d : q11EdgeS002G011082P06AtanP5 = N3.frac (1037765529128172879759389833880273970354308815072646551385309584103453533338451416237486099378043928833873660801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G011082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P06AtanP5_exact : (q11EdgeS002G011082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G011082P06AtanP5 := by
  have hBridge1 : q11EdgeS002G011082P06AtanP5 = N3.frac (1037765529128172879759389833880273970354308815072646551385309584103453533338451416237486099378043928833873660801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e8141f74cfcee53d
  have hBridge2 : q11EdgeS002G011082P06AtanP4 = N3.frac (64994916883366574644410600938385938618416688418161734081018763176853534429131860204541441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_67fba827cb396851
  have hBridge3 : q11EdgeS002G011082P06AtanDown = N3.frac (126360089281) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (126360089281 : Int) * (126360089281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15966872163102291096961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G011082P06AtanDown * q11EdgeS002G011082P06AtanDown) = N3.frac (15966872163102291096961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P06AtanDown ^ 2) = (q11EdgeS002G011082P06AtanDown * q11EdgeS002G011082P06AtanDown) := pow_two q11EdgeS002G011082P06AtanDown
  have hBridge10 : (q11EdgeS002G011082P06AtanDown ^ 2) = N3.frac (15966872163102291096961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (64994916883366574644410600938385938618416688418161734081018763176853534429131860204541441 : Int) * (15966872163102291096961 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1037765529128172879759389833880273970354308815072646551385309584103453533338451416237486099378043928833873660801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P06AtanP4 * (q11EdgeS002G011082P06AtanDown ^ 2)) = N3.frac (1037765529128172879759389833880273970354308815072646551385309584103453533338451416237486099378043928833873660801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1037765529128172879759389833880273970354308815072646551385309584103453533338451416237486099378043928833873660801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1037765529128172879759389833880273970354308815072646551385309584103453533338451416237486099378043928833873660801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082P06AtanP4 * (q11EdgeS002G011082P06AtanDown ^ 2)) = q11EdgeS002G011082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P06AtanDown ^ 2) 4 q11EdgeS002G011082P06AtanP4 q11EdgeS002G011082P06AtanP5 q11EdgeS002G011082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_46933e2406b065b0 : q11EdgeS002G011082P06AtanP6 = N3.frac (16569869538863743387244581078288379071911345454055712086578781792205176505164241325083924577106677681083099579421254336861219115925761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G011082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P06AtanP6_exact : (q11EdgeS002G011082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G011082P06AtanP6 := by
  have hBridge1 : q11EdgeS002G011082P06AtanP6 = N3.frac (16569869538863743387244581078288379071911345454055712086578781792205176505164241325083924577106677681083099579421254336861219115925761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_46933e2406b065b0
  have hBridge2 : q11EdgeS002G011082P06AtanP5 = N3.frac (1037765529128172879759389833880273970354308815072646551385309584103453533338451416237486099378043928833873660801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e8141f74cfcee53d
  have hBridge3 : q11EdgeS002G011082P06AtanDown = N3.frac (126360089281) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (126360089281 : Int) * (126360089281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15966872163102291096961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G011082P06AtanDown * q11EdgeS002G011082P06AtanDown) = N3.frac (15966872163102291096961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P06AtanDown ^ 2) = (q11EdgeS002G011082P06AtanDown * q11EdgeS002G011082P06AtanDown) := pow_two q11EdgeS002G011082P06AtanDown
  have hBridge10 : (q11EdgeS002G011082P06AtanDown ^ 2) = N3.frac (15966872163102291096961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1037765529128172879759389833880273970354308815072646551385309584103453533338451416237486099378043928833873660801 : Int) * (15966872163102291096961 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (16569869538863743387244581078288379071911345454055712086578781792205176505164241325083924577106677681083099579421254336861219115925761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P06AtanP5 * (q11EdgeS002G011082P06AtanDown ^ 2)) = N3.frac (16569869538863743387244581078288379071911345454055712086578781792205176505164241325083924577106677681083099579421254336861219115925761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16569869538863743387244581078288379071911345454055712086578781792205176505164241325083924577106677681083099579421254336861219115925761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (16569869538863743387244581078288379071911345454055712086578781792205176505164241325083924577106677681083099579421254336861219115925761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082P06AtanP5 * (q11EdgeS002G011082P06AtanDown ^ 2)) = q11EdgeS002G011082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P06AtanDown ^ 2) 5 q11EdgeS002G011082P06AtanP5 q11EdgeS002G011082P06AtanP6 q11EdgeS002G011082P06AtanP5_exact hBridge19
def q11EdgeS002G011082P06AtanSeries : QI := ⟨((17691037758455979535436188181668449323922987416534383952828097075418109219122633851395904978754211471899089911591085092441804257053430530314674557960089119522999 : Rat) / (45045 * 2 ^ 520)), ((17691037758611108526331708091983016634586957815190056578613517501819820255255844335991967336555975865080445722257849143572084689292577493609936638300781084639049 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G011082P06AtanShifted : QI := ⟨((17691037758455979535436188181668449323922987416534383952828097075418109219122633851395904978754211471899089911591085092441804257053430530314674557960089119522999 : Rat) / (45045 * 2 ^ 520)), ((17691037758611108526331708091983016634586957815190056578613517501819820255255844335991967336555975865080445722257849143572084689292577493609936638300781084639049 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G011082P06AtanPositive : QI := ⟨((4294844828872887263528855274721963193686397773891921646976926324995247684391173035905175181686355494110956014112804392236154945545319803679009548373445517579325474394427249307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4294844828875846114230541789324929990507846475796070245065480224934576812972194239916970117667002255725774731272089977681609756891482983103695359992523391871077211850957499749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G011082P06AtanValue : QI := ⟨((1601300669419 : Rat) / 1099511627776), ((1601300669421 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f401b7c05d48e65f : q11EdgeS002G011082P06AtanSeries.lo = N3.frac (17691037758455979535436188181668449323922987416534383952828097075418109219122633851395904978754211471899089911591085092441804257053430530314674557960089119522999) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G011082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3e65936da754a8ab : q11EdgeS002G011082P06AtanSeries.hi = N3.frac (17691037758611108526331708091983016634586957815190056578613517501819820255255844335991967336555975865080445722257849143572084689292577493609936638300781084639049) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G011082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P06AtanSeries_exact : atser q11EdgeS002G011082P06AtanRatio = q11EdgeS002G011082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G011082P06AtanRatio q11EdgeS002G011082P06AtanDown q11EdgeS002G011082P06AtanUp q11EdgeS002G011082P06AtanH0 q11EdgeS002G011082P06AtanP6 q11EdgeS002G011082P06AtanSeries
    q11EdgeS002G011082P06AtanDown_exact q11EdgeS002G011082P06AtanUp_exact q11EdgeS002G011082P06AtanH0_exact q11EdgeS002G011082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P06AtanDown = N3.frac (126360089281) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G011082P06AtanUp = N3.frac (63180044641) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G011082P06AtanH0 = N3.frac (8908413756889478019904722810595719644406320303235005142573114251294652550208283207632172953326331541652983947682828066003013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b7db85328d33cff0
  have hBridge7 : q11EdgeS002G011082P06AtanP6 = N3.frac (16569869538863743387244581078288379071911345454055712086578781792205176505164241325083924577106677681083099579421254336861219115925761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_46933e2406b065b0
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (126360089281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 126360089281 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G011082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (126360089281 : Int) * (8908413756889478019904722810595719644406320303235005142573114251294652550208283207632172953326331541652983947682828066003013 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1125667957672643071444647869460432387063628205757458242940032850863805766082193001262134434990348699531477421949261987490713283495003653 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G011082P06AtanDown * q11EdgeS002G011082P06AtanH0) = N3.frac (1125667957672643071444647869460432387063628205757458242940032850863805766082193001262134434990348699531477421949261987490713283495003653) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (126360089281 : Int) * (16569869538863743387244581078288379071911345454055712086578781792205176505164241325083924577106677681083099579421254336861219115925761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2093770194305344913706098621635962830191489530891313262808125669103263293062917091406234454381069960442950507635883248314792096794883048927867841 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G011082P06AtanDown * q11EdgeS002G011082P06AtanP6) = N3.frac (2093770194305344913706098621635962830191489530891313262808125669103263293062917091406234454381069960442950507635883248314792096794883048927867841) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2093770194305344913706098621635962830191489530891313262808125669103263293062917091406234454381069960442950507635883248314792096794883048927867841 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2093770194305344913706098621635962830191489530891313262808125669103263293062917091406234454381069960442950507635883248314792096794883048927867841 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G011082P06AtanDown * q11EdgeS002G011082P06AtanP6) / (13 : Rat)) = N3.frac (2093770194305344913706098621635962830191489530891313262808125669103263293062917091406234454381069960442950507635883248314792096794883048927867841) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1125667957672643071444647869460432387063628205757458242940032850863805766082193001262134434990348699531477421949261987490713283495003653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2093770194305344913706098621635962830191489530891313262808125669103263293062917091406234454381069960442950507635883248314792096794883048927867841 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17691037758455979535436188181668449323922987416534383952828097075418109219122633851395904978754211471899089911591085092441804257053430530314674557960089119522999 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G011082P06AtanDown * q11EdgeS002G011082P06AtanH0) - ((q11EdgeS002G011082P06AtanDown * q11EdgeS002G011082P06AtanP6) / (13 : Rat))) = N3.frac (17691037758455979535436188181668449323922987416534383952828097075418109219122633851395904978754211471899089911591085092441804257053430530314674557960089119522999) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1125667957672643071444647869460432387063628205757458242940032850863805766082193001262134434990348699531477421949261987490713283495003653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2093770194305344913706098621635962830191489530891313262808125669103263293062917091406234454381069960442950507635883248314792096794883048927867841 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17691037758470489362882724221920432587370924638947610975277173876329369530009519466016830994197656676667950726416954739459720927964252039545463097489159243661129 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G011082P06AtanDown * q11EdgeS002G011082P06AtanH0) + ((q11EdgeS002G011082P06AtanDown * q11EdgeS002G011082P06AtanP6) / (13 : Rat))) = N3.frac (17691037758470489362882724221920432587370924638947610975277173876329369530009519466016830994197656676667950726416954739459720927964252039545463097489159243661129) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((63180044641 : Int) * 1099511627776 - (126360089281 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G011082P06AtanUp - q11EdgeS002G011082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((17691037758470489362882724221920432587370924638947610975277173876329369530009519466016830994197656676667950726416954739459720927964252039545463097489159243661129 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17691037758611108526331708091983016634586957815190056578613517501819820255255844335991967336555975865080445722257849143572084689292577493609936638300781084639049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G011082P06AtanDown * q11EdgeS002G011082P06AtanH0) + ((q11EdgeS002G011082P06AtanDown * q11EdgeS002G011082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G011082P06AtanUp - q11EdgeS002G011082P06AtanDown)) = N3.frac (17691037758611108526331708091983016634586957815190056578613517501819820255255844335991967336555975865080445722257849143572084689292577493609936638300781084639049) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G011082P06AtanSeries.lo = N3.frac (17691037758455979535436188181668449323922987416534383952828097075418109219122633851395904978754211471899089911591085092441804257053430530314674557960089119522999) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f401b7c05d48e65f
  have hBridge52 : q11EdgeS002G011082P06AtanSeries.hi = N3.frac (17691037758611108526331708091983016634586957815190056578613517501819820255255844335991967336555975865080445722257849143572084689292577493609936638300781084639049) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3e65936da754a8ab
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (17691037758455979535436188181668449323922987416534383952828097075418109219122633851395904978754211471899089911591085092441804257053430530314674557960089119522999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17691037758455979535436188181668449323922987416534383952828097075418109219122633851395904978754211471899089911591085092441804257053430530314674557960089119522999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G011082P06AtanDown * q11EdgeS002G011082P06AtanH0) - ((q11EdgeS002G011082P06AtanDown * q11EdgeS002G011082P06AtanP6) / (13 : Rat))) = q11EdgeS002G011082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (17691037758611108526331708091983016634586957815190056578613517501819820255255844335991967336555975865080445722257849143572084689292577493609936638300781084639049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17691037758611108526331708091983016634586957815190056578613517501819820255255844335991967336555975865080445722257849143572084689292577493609936638300781084639049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G011082P06AtanDown * q11EdgeS002G011082P06AtanH0) + ((q11EdgeS002G011082P06AtanDown * q11EdgeS002G011082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G011082P06AtanUp - q11EdgeS002G011082P06AtanDown)) = q11EdgeS002G011082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ec2ee621b6e68784 : q11EdgeS002G011082P06AtanShifted.lo = N3.frac (17691037758455979535436188181668449323922987416534383952828097075418109219122633851395904978754211471899089911591085092441804257053430530314674557960089119522999) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G011082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9e6d933cc4581845 : q11EdgeS002G011082P06AtanShifted.hi = N3.frac (17691037758611108526331708091983016634586957815190056578613517501819820255255844335991967336555975865080445722257849143572084689292577493609936638300781084639049) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G011082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P06AtanShifted_exact : atanS q11EdgeS002G011082P06AtanReduced = q11EdgeS002G011082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G011082P06AtanReduced q11EdgeS002G011082P06AtanRatio q11EdgeS002G011082P06AtanIndex q11EdgeS002G011082P06AtanSeries q11EdgeS002G011082P06AtanShifted
    q11EdgeS002G011082P06AtanIndex_exact q11EdgeS002G011082P06AtanRatio_exact q11EdgeS002G011082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P06AtanSeries.lo = N3.frac (17691037758455979535436188181668449323922987416534383952828097075418109219122633851395904978754211471899089911591085092441804257053430530314674557960089119522999) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f401b7c05d48e65f
  have hBridge5 : q11EdgeS002G011082P06AtanSeries.hi = N3.frac (17691037758611108526331708091983016634586957815190056578613517501819820255255844335991967336555975865080445722257849143572084689292577493609936638300781084639049) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3e65936da754a8ab
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (17691037758455979535436188181668449323922987416534383952828097075418109219122633851395904978754211471899089911591085092441804257053430530314674557960089119522999 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17691037758455979535436188181668449323922987416534383952828097075418109219122633851395904978754211471899089911591085092441804257053430530314674557960089119522999 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G011082P06AtanSeries.lo) = N3.frac (17691037758455979535436188181668449323922987416534383952828097075418109219122633851395904978754211471899089911591085092441804257053430530314674557960089119522999) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (17691037758611108526331708091983016634586957815190056578613517501819820255255844335991967336555975865080445722257849143572084689292577493609936638300781084639049 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17691037758611108526331708091983016634586957815190056578613517501819820255255844335991967336555975865080445722257849143572084689292577493609936638300781084639049 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G011082P06AtanSeries.hi) = N3.frac (17691037758611108526331708091983016634586957815190056578613517501819820255255844335991967336555975865080445722257849143572084689292577493609936638300781084639049) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G011082P06AtanShifted.lo = N3.frac (17691037758455979535436188181668449323922987416534383952828097075418109219122633851395904978754211471899089911591085092441804257053430530314674557960089119522999) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ec2ee621b6e68784
  have hBridge17 : q11EdgeS002G011082P06AtanShifted.hi = N3.frac (17691037758611108526331708091983016634586957815190056578613517501819820255255844335991967336555975865080445722257849143572084689292577493609936638300781084639049) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e6d933cc4581845
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (17691037758455979535436188181668449323922987416534383952828097075418109219122633851395904978754211471899089911591085092441804257053430530314674557960089119522999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17691037758455979535436188181668449323922987416534383952828097075418109219122633851395904978754211471899089911591085092441804257053430530314674557960089119522999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G011082P06AtanSeries.lo) = q11EdgeS002G011082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (17691037758611108526331708091983016634586957815190056578613517501819820255255844335991967336555975865080445722257849143572084689292577493609936638300781084639049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17691037758611108526331708091983016634586957815190056578613517501819820255255844335991967336555975865080445722257849143572084689292577493609936638300781084639049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G011082P06AtanSeries.hi) = q11EdgeS002G011082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G011082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9585657c1fbe0f55 : q11EdgeS002G011082P06AtanPositive.lo = N3.frac (4294844828872887263528855274721963193686397773891921646976926324995247684391173035905175181686355494110956014112804392236154945545319803679009548373445517579325474394427249307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G011082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_da877f6452b65fa5 : q11EdgeS002G011082P06AtanPositive.hi = N3.frac (4294844828875846114230541789324929990507846475796070245065480224934576812972194239916970117667002255725774731272089977681609756891482983103695359992523391871077211850957499749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G011082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P06AtanPositive_exact : atanP q11EdgeS002G011082P06AtanMagnitude = q11EdgeS002G011082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G011082P06AtanMagnitude q11EdgeS002G011082P06AtanReduced q11EdgeS002G011082P06AtanShifted q11EdgeS002G011082P06AtanPositive
    q11EdgeS002G011082P06AtanReduced_exact q11EdgeS002G011082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P06AtanMagnitude = N3.frac (36476989747255644187) (4192075431250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4192075431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4192075431249999999 rfl
  have hInt7 : (1 : Int) * 4192075431250000000 < (36476989747255644187 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32284914316005644186 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G011082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G011082P06AtanShifted.lo = N3.frac (17691037758455979535436188181668449323922987416534383952828097075418109219122633851395904978754211471899089911591085092441804257053430530314674557960089119522999) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ec2ee621b6e68784
  have hBridge24 : q11EdgeS002G011082P06AtanShifted.hi = N3.frac (17691037758611108526331708091983016634586957815190056578613517501819820255255844335991967336555975865080445722257849143572084689292577493609936638300781084639049) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e6d933cc4581845
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (17691037758611108526331708091983016634586957815190056578613517501819820255255844335991967336555975865080445722257849143572084689292577493609936638300781084639049 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4294844828872887263528855274721963193686397773891921646976926324995247684391173035905175181686355494110956014112804392236154945545319803679009548373445517579325474394427249307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G011082P06AtanShifted.hi) = N3.frac (4294844828872887263528855274721963193686397773891921646976926324995247684391173035905175181686355494110956014112804392236154945545319803679009548373445517579325474394427249307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (17691037758455979535436188181668449323922987416534383952828097075418109219122633851395904978754211471899089911591085092441804257053430530314674557960089119522999 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4294844828875846114230541789324929990507846475796070245065480224934576812972194239916970117667002255725774731272089977681609756891482983103695359992523391871077211850957499749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G011082P06AtanShifted.lo) = N3.frac (4294844828875846114230541789324929990507846475796070245065480224934576812972194239916970117667002255725774731272089977681609756891482983103695359992523391871077211850957499749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G011082P06AtanPositive.lo = N3.frac (4294844828872887263528855274721963193686397773891921646976926324995247684391173035905175181686355494110956014112804392236154945545319803679009548373445517579325474394427249307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9585657c1fbe0f55
  have hBridge46 : q11EdgeS002G011082P06AtanPositive.hi = N3.frac (4294844828875846114230541789324929990507846475796070245065480224934576812972194239916970117667002255725774731272089977681609756891482983103695359992523391871077211850957499749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_da877f6452b65fa5
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4294844828872887263528855274721963193686397773891921646976926324995247684391173035905175181686355494110956014112804392236154945545319803679009548373445517579325474394427249307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4294844828872887263528855274721963193686397773891921646976926324995247684391173035905175181686355494110956014112804392236154945545319803679009548373445517579325474394427249307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G011082P06AtanShifted.hi) = q11EdgeS002G011082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4294844828875846114230541789324929990507846475796070245065480224934576812972194239916970117667002255725774731272089977681609756891482983103695359992523391871077211850957499749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4294844828875846114230541789324929990507846475796070245065480224934576812972194239916970117667002255725774731272089977681609756891482983103695359992523391871077211850957499749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G011082P06AtanShifted.lo) = q11EdgeS002G011082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G011082P06AtanValue_exact : atanI q11EdgeS002G011082P06AtanArgument = q11EdgeS002G011082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G011082P06AtanArgument q11EdgeS002G011082P06AtanMagnitude q11EdgeS002G011082P06AtanPositive q11EdgeS002G011082P06AtanValue
    q11EdgeS002G011082P06AtanMagnitude_exact q11EdgeS002G011082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P06AtanArgument = N3.frac (36476989747255644187) (4192075431250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4192075431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4192075431249999999 rfl
  have hInt7 : (0 : Int) * 4192075431250000000 ≤ (36476989747255644187 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36476989747255644187 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G011082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G011082P06AtanPositive.lo = N3.frac (4294844828872887263528855274721963193686397773891921646976926324995247684391173035905175181686355494110956014112804392236154945545319803679009548373445517579325474394427249307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9585657c1fbe0f55
  have hBridge10 : q11EdgeS002G011082P06AtanPositive.hi = N3.frac (4294844828875846114230541789324929990507846475796070245065480224934576812972194239916970117667002255725774731272089977681609756891482983103695359992523391871077211850957499749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_da877f6452b65fa5
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1601300669419 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4294844828872887263528855274721963193686397773891921646976926324995247684391173035905175181686355494110956014112804392236154945545319803679009548373445517579325474394427249307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 276483812674747925447530772524379797337288691714807644800340924541938396164354148853511579399053417344168837757034441324052048254814686800537270814442665920112748749737951232 rfl
  have hInt13 : (4294844828872887263528855274721963193686397773891921646976926324995247684391173035905175181686355494110956014112804392236154945545319803679009548373445517579325474394427249307 : Int) * 1099511627776 < ((1601300669419 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2672513785978886285247351825347604278894684127565389424045156268975868541016617157640826446777353637833064975973484426648151778167373463801206399690826172479887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G011082P06AtanPositive.lo) = N3.frac (1601300669419) 1099511627776 := root129_rdn_cert (1601300669419 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1601300669421 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4294844828875846114230541789324929990507846475796070245065480224934576812972194239916970117667002255725774731272089977681609756891482983103695359992523391871077211850957499749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 580776965378613174328665306684120782217931684168911292159641538554360582363414405953805249595008389125171750411669257222719443184474466862801218939029808825878453218101428223 rfl
  have hInt17 : (4294844828875846114230541789324929990507846475796070245065480224934576812972194239916970117667002255725774731272089977681609756891482983103695359992523391871077211850957499749 : Int) * 1099511627776 ≤ (1601300669421 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2368220633275021036366217291187863294014041135111285776685855654963446354817556900540532776581398666052062063318849610749484383237713683738942451566239029574121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G011082P06AtanPositive.hi) = N3.frac (1601300669421) 1099511627776 := root129_rup_cert (1601300669421 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G011082P06AtanValue.lo = N3.frac (1601300669419) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G011082P06AtanValue.hi = N3.frac (1601300669421) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1601300669419 : Int) * 1099511627776 = (1601300669419 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G011082P06AtanPositive.lo) = q11EdgeS002G011082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1601300669421 : Int) * 1099511627776 = (1601300669421 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G011082P06AtanPositive.hi) = q11EdgeS002G011082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G011082P06 : EV := ⟨⟨((-378544962331 : Rat) / 549755813888), ((-757089924659 : Rat) / 1099511627776)⟩, ⟨((372311252391 : Rat) / 1099511627776), ((46538906549 : Rat) / 137438953472)⟩, ⟨((1601300669419 : Rat) / 1099511627776), ((1601300669421 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G011082P06AtU_exact : edge q11EdgeS002G011082P06U q11EdgeS002G011082Y = q11EdgeS002G011082P06 := by
  refine q11Edge082_exact q11EdgeS002G011082P06U q11EdgeS002G011082Y q11EdgeS002G011082P06LogArgument q11EdgeS002G011082P06AtanArgument q11EdgeS002G011082P06LogValue q11EdgeS002G011082P06AtanValue q11EdgeS002G011082P06
    q11EdgeS002G011082P06LogArgument_exact q11EdgeS002G011082P06AtanArgument_exact q11EdgeS002G011082P06LogValue_exact q11EdgeS002G011082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P06U = N3.frac (109430969241766932561) (78511046564278445000) := rfl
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
  have hInt18 : (0 : Int) * 78511046564278445000 ≤ (109430969241766932561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109430969241766932561 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G011082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15702209312855689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15702209312855688 rfl
  have hInt22 : (0 : Int) * 15702209312855689 ≤ (2515245258750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2515245258750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G011082P06LogValue.lo = N3.frac (372311252391) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G011082P06LogValue.hi = N3.frac (46538906549) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (372311252391 : Int) * (1099511627776 : Int) = (372311252391 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P06LogValue.lo) = N3.frac (372311252391) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (46538906549 : Int) * (137438953472 : Int) = (46538906549 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P06LogValue.hi) = N3.frac (46538906549) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G011082P06AtanValue.lo = N3.frac (1601300669419) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G011082P06AtanValue.hi = N3.frac (1601300669421) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((372311252391 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-727200375385 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P06LogValue.lo) - (1 : Rat)) = N3.frac (-727200375385) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (17264761721257425055372017664000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (109430969241766932561 : Int) * (-727200375385 : Int) * (17264761721257425055372017664000 : Int) = (-15915648382271460435807835882197 : Int) * 78511046564278445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G011082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P06LogValue.lo) - (1 : Rat))) = N3.frac (-15915648382271460435807835882197) (17264761721257425055372017664000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1079047607578589065960751104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2515245258750000 : Int) * (1601300669419 : Int) * (1079047607578589065960751104 : Int) = (251728994786833804197890625 : Int) * 15702209312855689 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G011082Y * q11EdgeS002G011082P06AtanValue.lo) = N3.frac (251728994786833804197890625) (1079047607578589065960751104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (17264761721257425055372017664000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1079047607578589065960751104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (17264761721257425055372017664000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-15915648382271460435807835882197 : Int) * 1079047607578589065960751104 + (251728994786833804197890625 : Int) * 17264761721257425055372017664000) * (17264761721257425055372017664000 : Int) = (-11887984465682119568641585882197 : Int) * 17264761721257425055372017664000 * 1079047607578589065960751104 := rfl
  have hBridge57 : ((q11EdgeS002G011082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082P06AtanValue.lo)) = N3.frac (-11887984465682119568641585882197) (17264761721257425055372017664000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((46538906549 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-90900046923 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P06LogValue.hi) - (1 : Rat)) = N3.frac (-90900046923) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10790476075785890659607511040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (109430969241766932561 : Int) * (-90900046923 : Int) * (10790476075785890659607511040000 : Int) = (-9947280238905983901224676559803 : Int) * 78511046564278445000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS002G011082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P06LogValue.hi) - (1 : Rat))) = N3.frac (-9947280238905983901224676559803) (10790476075785890659607511040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1079047607578589065960751104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2515245258750000 : Int) * (1601300669421 : Int) * (1079047607578589065960751104 : Int) = (251728994787148209855234375 : Int) * 15702209312855689 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G011082Y * q11EdgeS002G011082P06AtanValue.hi) = N3.frac (251728994787148209855234375) (1079047607578589065960751104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10790476075785890659607511040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1079047607578589065960751104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10790476075785890659607511040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-9947280238905983901224676559803 : Int) * 1079047607578589065960751104 + (251728994787148209855234375 : Int) * 10790476075785890659607511040000) * (10790476075785890659607511040000 : Int) = (-7429990291034501802672332809803 : Int) * 10790476075785890659607511040000 * 1079047607578589065960751104 := rfl
  have hBridge77 : ((q11EdgeS002G011082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082P06AtanValue.hi)) = N3.frac (-7429990291034501802672332809803) (10790476075785890659607511040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (17264761721257425055372017664000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-757089924662 : Int) * 17264761721257425055372017664000 ≤ (-11887984465682119568641585882197 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16216481984738973160168780464128 rfl
  have hInt80 : (-11887984465682119568641585882197 : Int) * 1099511627776 < ((-757089924662 : Int)+1) * 17264761721257425055372017664000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1048279736518451895203237199871 rfl
  have hBridge81 : (rdn ((q11EdgeS002G011082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082P06AtanValue.lo))) = N3.frac (-757089924662) 1099511627776 := root129_rdn_cert (-757089924662 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10790476075785890659607511040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-757089924659 : Int)-1) * 10790476075785890659607511040000 < (-7429990291034501802672332809803 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7051353739785243978009906511871 rfl
  have hInt84 : (-7429990291034501802672332809803 : Int) * 1099511627776 ≤ (-757089924659 : Int) * 10790476075785890659607511040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3739122336000646681597604528128 rfl
  have hBridge85 : (rup ((q11EdgeS002G011082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082P06AtanValue.hi))) = N3.frac (-757089924659) 1099511627776 := root129_rup_cert (-757089924659 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G011082P06.g.lo = N3.frac (-378544962331) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-757089924662 : Int) * 549755813888 = (-378544962331 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G011082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082P06AtanValue.lo))) = q11EdgeS002G011082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G011082P06.g.hi = N3.frac (-757089924659) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-757089924659 : Int) * 1099511627776 = (-757089924659 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G011082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082P06AtanValue.hi))) = q11EdgeS002G011082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G011082P06.l.lo = N3.frac (372311252391) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (372311252391 : Int) * 1099511627776 = (372311252391 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P06LogValue.lo) = q11EdgeS002G011082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G011082P06.l.hi = N3.frac (46538906549) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (46538906549 : Int) * 137438953472 = (46538906549 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P06LogValue.hi) = q11EdgeS002G011082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G011082P06.a.lo = N3.frac (1601300669419) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1601300669419 : Int) * 1099511627776 = (1601300669419 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G011082P06AtanValue.lo = q11EdgeS002G011082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G011082P06.a.hi = N3.frac (1601300669421) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1601300669421 : Int) * 1099511627776 = (1601300669421 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G011082P06AtanValue.hi = q11EdgeS002G011082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G011082P06_exact : edge (q11EdgeS002G011082X - pinnedEdge 6) q11EdgeS002G011082Y = q11EdgeS002G011082P06 := by
  rw [q11EdgeS002G011082P06U_exact]
  exact q11EdgeS002G011082P06AtU_exact

end Li2Lean.P0.Q11Data
end
