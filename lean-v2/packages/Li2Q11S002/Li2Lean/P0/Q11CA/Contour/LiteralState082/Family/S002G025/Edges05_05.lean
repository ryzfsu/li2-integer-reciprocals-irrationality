/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G025.Coordinates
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
def q11EdgeS002G025082P05U : Rat := ((3811644873450407723813 : Rat) / 2516440817937565622500)
def q11EdgeS002G025082P05LogArgument : Rat := ((14744179874666744414046335039168407687258969 : Rat) / 6332474390182284292029056461493812506250000)
def q11EdgeS002G025082P05AtanArgument : Rat := ((3811644873450407723813 : Rat) / 464266338825000000000)
theorem q11EdgeS002G025082P05U_exact : q11EdgeS002G025082X - pinnedEdge 5 = q11EdgeS002G025082P05U := by
  have hBridge1 : q11EdgeS002G025082X = N3.frac (12027061178291555287001) (5032881635875131245000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2516440817937565622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027061178291555287001 : Int) * 32 - (28 : Int) * 5032881635875131245000) * (2516440817937565622500 : Int) = (3811644873450407723813 : Int) * 5032881635875131245000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G025082X - pinnedEdge 5) = N3.frac (3811644873450407723813) (2516440817937565622500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G025082P05U = N3.frac (3811644873450407723813) (2516440817937565622500) := rfl
  have hInt9 : (2516440817937565622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2516440817937565622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3811644873450407723813 : Int) * 2516440817937565622500 = (3811644873450407723813 : Int) * 2516440817937565622500 := rfl
  have hBridge12 : (q11EdgeS002G025082X - pinnedEdge 5) = q11EdgeS002G025082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G025082P05LogArgument_exact : q11EdgeS002G025082P05U ^ 2 + q11EdgeS002G025082Y ^ 2 = q11EdgeS002G025082P05LogArgument := by
  have hBridge1 : q11EdgeS002G025082P05U = N3.frac (3811644873450407723813) (2516440817937565622500) := rfl
  have hInt2 : (2516440817937565622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2516440817937565622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6332474390182284292029056461493812506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3811644873450407723813 : Int) * (3811644873450407723813 : Int) * (6332474390182284292029056461493812506250000 : Int) = (14528636641300774711665710039168407687258969 : Int) * 2516440817937565622500 * 2516440817937565622500 := rfl
  have hBridge6 : (q11EdgeS002G025082P05U * q11EdgeS002G025082P05U) = N3.frac (14528636641300774711665710039168407687258969) (6332474390182284292029056461493812506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P05U ^ 2) = (q11EdgeS002G025082P05U * q11EdgeS002G025082P05U) := pow_two q11EdgeS002G025082P05U
  have hBridge8 : (q11EdgeS002G025082P05U ^ 2) = N3.frac (14528636641300774711665710039168407687258969) (6332474390182284292029056461493812506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082Y = N3.frac (810945570000000) (4395529812991381) := rfl
  have hInt10 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19320682336896044826083580287161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (810945570000000 : Int) * (810945570000000 : Int) * (19320682336896044826083580287161 : Int) = (657632717502624900000000000000 : Int) * 4395529812991381 * 4395529812991381 := rfl
  have hBridge14 : (q11EdgeS002G025082Y * q11EdgeS002G025082Y) = N3.frac (657632717502624900000000000000) (19320682336896044826083580287161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G025082Y ^ 2) = (q11EdgeS002G025082Y * q11EdgeS002G025082Y) := pow_two q11EdgeS002G025082Y
  have hBridge16 : (q11EdgeS002G025082Y ^ 2) = N3.frac (657632717502624900000000000000) (19320682336896044826083580287161) := hBridge15.trans hBridge14
  have hInt17 : (6332474390182284292029056461493812506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19320682336896044826083580287161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6332474390182284292029056461493812506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((14528636641300774711665710039168407687258969 : Int) * 19320682336896044826083580287161 + (657632717502624900000000000000 : Int) * 6332474390182284292029056461493812506250000) * (6332474390182284292029056461493812506250000 : Int) = (14744179874666744414046335039168407687258969 : Int) * 6332474390182284292029056461493812506250000 * 19320682336896044826083580287161 := rfl
  have hBridge21 : ((q11EdgeS002G025082P05U ^ 2) + (q11EdgeS002G025082Y ^ 2)) = N3.frac (14744179874666744414046335039168407687258969) (6332474390182284292029056461493812506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G025082P05LogArgument = N3.frac (14744179874666744414046335039168407687258969) (6332474390182284292029056461493812506250000) := rfl
  have hInt23 : (6332474390182284292029056461493812506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6332474390182284292029056461493812506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14744179874666744414046335039168407687258969 : Int) * 6332474390182284292029056461493812506250000 = (14744179874666744414046335039168407687258969 : Int) * 6332474390182284292029056461493812506250000 := rfl
  have hBridge26 : ((q11EdgeS002G025082P05U ^ 2) + (q11EdgeS002G025082Y ^ 2)) = q11EdgeS002G025082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G025082P05AtanArgument_exact : q11EdgeS002G025082P05U / q11EdgeS002G025082Y = q11EdgeS002G025082P05AtanArgument := by
  have hBridge1 : q11EdgeS002G025082P05U = N3.frac (3811644873450407723813) (2516440817937565622500) := rfl
  have hBridge2 : q11EdgeS002G025082Y = N3.frac (810945570000000) (4395529812991381) := rfl
  have hInt3 : (2516440817937565622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (464266338825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (810945570000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3811644873450407723813 : Int) * 4395529812991381 * (464266338825000000000 : Int) = (3811644873450407723813 : Int) * 2516440817937565622500 * (810945570000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G025082P05U / q11EdgeS002G025082Y) = N3.frac (3811644873450407723813) (464266338825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G025082P05AtanArgument = N3.frac (3811644873450407723813) (464266338825000000000) := rfl
  have hInt10 : (464266338825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (464266338825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3811644873450407723813 : Int) * 464266338825000000000 = (3811644873450407723813 : Int) * 464266338825000000000 := rfl
  have hBridge13 : (q11EdgeS002G025082P05U / q11EdgeS002G025082Y) = q11EdgeS002G025082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G025082P05LogK : Int := 1
def q11EdgeS002G025082P05LogDown : Rat := ((320005187059 : Rat) / 274877906944)
def q11EdgeS002G025082P05LogUp : Rat := ((1280020748237 : Rat) / 1099511627776)
def q11EdgeS002G025082P05LogY : Rat := ((45127280115 : Rat) / 594883094003)
theorem q11EdgeS002G025082P05LogK_exact : logRed q11EdgeS002G025082P05LogArgument = q11EdgeS002G025082P05LogK := by
  have hBridge1 : q11EdgeS002G025082P05LogArgument = N3.frac (14744179874666744414046335039168407687258969) (6332474390182284292029056461493812506250000) := rfl
  have hInt2 : (6332474390182284292029056461493812506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2517020882621121665810157702257800169497129 : Int) * 14744179874666744414046335039168407687258969 + (-5860490916346207695952514556207385131820020 : Int) * 6332474390182284292029056461493812506250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G025082P05LogArgument.num = (14744179874666744414046335039168407687258969 : Int) ∧ q11EdgeS002G025082P05LogArgument.den = (6332474390182284292029056461493812506250000 : Nat) := N3.canonical hInt2 (2517020882621121665810157702257800169497129) (-5860490916346207695952514556207385131820020) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14744179874666744414046335039168407687258969 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14744179874666744414046335039168407687258969 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14744179874666744414046335039168407687258969 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6332474390182284292029056461493812506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6332474390182284292029056461493812506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6332474390182284292029056461493812506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6332474390182284292029056461493812506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12664948780364568584058112922987625012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14744179874666744414046335039168407687258969 : Int) * 1 * (12664948780364568584058112922987625012500000 : Int) = (14744179874666744414046335039168407687258969 : Int) * 6332474390182284292029056461493812506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G025082P05LogArgument / pow2z (1 : Int)) = N3.frac (14744179874666744414046335039168407687258969) (12664948780364568584058112922987625012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12664948780364568584058112922987625012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12664948780364568584058112922987625012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14744179874666744414046335039168407687258969 : Int) * 3 ≤ (4 : Int) * 12664948780364568584058112922987625012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6427255497458041094093446574445276988223093 rfl
  have hBridge42 : (q11EdgeS002G025082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12664948780364568584058112922987625012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12664948780364568584058112922987625012499999 rfl
  have hInt45 : (2 : Int) * 12664948780364568584058112922987625012500000 ≤ (14744179874666744414046335039168407687258969 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18902642063271096074022779271529973036776907 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G025082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G025082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G025082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14744179874666744414046335039168407687258969 : Int) - (Nat.log2 6332474390182284292029056461493812506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G025082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G025082P05LogDown_exact : rdn (q11EdgeS002G025082P05LogArgument / pow2z q11EdgeS002G025082P05LogK) = q11EdgeS002G025082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G025082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G025082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G025082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P05LogArgument = N3.frac (14744179874666744414046335039168407687258969) (6332474390182284292029056461493812506250000) := rfl
  have hInt10 : (6332474390182284292029056461493812506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12664948780364568584058112922987625012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14744179874666744414046335039168407687258969 : Int) * 1 * (12664948780364568584058112922987625012500000 : Int) = (14744179874666744414046335039168407687258969 : Int) * 6332474390182284292029056461493812506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P05LogArgument / pow2z q11EdgeS002G025082P05LogK) = N3.frac (14744179874666744414046335039168407687258969) (12664948780364568584058112922987625012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12664948780364568584058112922987625012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1280020748236 : Int) * 12664948780364568584058112922987625012500000 ≤ (14744179874666744414046335039168407687258969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4101112393236392614319840543261687895522944 rfl
  have hInt18 : (14744179874666744414046335039168407687258969 : Int) * 1099511627776 < ((1280020748236 : Int)+1) * 12664948780364568584058112922987625012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8563836387128175969738272379725937116977055 rfl
  have hBridge19 : (rdn (q11EdgeS002G025082P05LogArgument / pow2z q11EdgeS002G025082P05LogK)) = N3.frac (1280020748236) 1099511627776 := root129_rdn_cert (1280020748236 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G025082P05LogDown = N3.frac (320005187059) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1280020748236 : Int) * 274877906944 = (320005187059 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G025082P05LogArgument / pow2z q11EdgeS002G025082P05LogK)) = q11EdgeS002G025082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G025082P05LogUp_exact : rup (q11EdgeS002G025082P05LogArgument / pow2z q11EdgeS002G025082P05LogK) = q11EdgeS002G025082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G025082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G025082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G025082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P05LogArgument = N3.frac (14744179874666744414046335039168407687258969) (6332474390182284292029056461493812506250000) := rfl
  have hInt10 : (6332474390182284292029056461493812506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12664948780364568584058112922987625012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14744179874666744414046335039168407687258969 : Int) * 1 * (12664948780364568584058112922987625012500000 : Int) = (14744179874666744414046335039168407687258969 : Int) * 6332474390182284292029056461493812506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P05LogArgument / pow2z q11EdgeS002G025082P05LogK) = N3.frac (14744179874666744414046335039168407687258969) (12664948780364568584058112922987625012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12664948780364568584058112922987625012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1280020748237 : Int)-1) * 12664948780364568584058112922987625012500000 < (14744179874666744414046335039168407687258969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4101112393236392614319840543261687895522943 rfl
  have hInt18 : (14744179874666744414046335039168407687258969 : Int) * 1099511627776 ≤ (1280020748237 : Int) * 12664948780364568584058112922987625012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8563836387128175969738272379725937116977056 rfl
  have hBridge19 : (rup (q11EdgeS002G025082P05LogArgument / pow2z q11EdgeS002G025082P05LogK)) = N3.frac (1280020748237) 1099511627776 := root129_rup_cert (1280020748237 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G025082P05LogUp = N3.frac (1280020748237) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1280020748237 : Int) * 1099511627776 = (1280020748237 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G025082P05LogArgument / pow2z q11EdgeS002G025082P05LogK)) = q11EdgeS002G025082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G025082P05LogY_exact : logCoordinate q11EdgeS002G025082P05LogDown = q11EdgeS002G025082P05LogY := by
  have hBridge1 : q11EdgeS002G025082P05LogDown = N3.frac (320005187059) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((320005187059 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (45127280115 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G025082P05LogDown - (1 : Rat)) = N3.frac (45127280115) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((320005187059 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (594883094003 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G025082P05LogDown + (1 : Rat)) = N3.frac (594883094003) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (594883094003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (594883094003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (45127280115 : Int) * 274877906944 * (594883094003 : Int) = (45127280115 : Int) * 274877906944 * (594883094003 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G025082P05LogDown - (1 : Rat)) / (q11EdgeS002G025082P05LogDown + (1 : Rat))) = N3.frac (45127280115) (594883094003) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G025082P05LogDown = ((q11EdgeS002G025082P05LogDown - (1 : Rat)) / (q11EdgeS002G025082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G025082P05LogDown = N3.frac (45127280115) (594883094003) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G025082P05LogY = N3.frac (45127280115) (594883094003) := rfl
  have hInt23 : (594883094003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (594883094003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45127280115 : Int) * 594883094003 = (45127280115 : Int) * 594883094003 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G025082P05LogDown = q11EdgeS002G025082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G025082P05LogH0 : Rat := ((428195542687926860440808291433949555431609995239361112703251492383573087600002997650553947650367471924251824841119079548 : Rat) / 427372913898165674638643595917487869756524353113493990640789361956797219927622439337388619716981224662269063444330086773)
def q11EdgeS002G025082P05LogH1 : Rat := ((1211844348251128128382653578661001261459146186931722801127422725786248934163320028970800157761677 : Rat) / 3622972144092413545437954286327432711288483621440700388392724045973076491337317612638815309659591)
def q11EdgeS002G025082P05LogH2 : Rat := ((3426651662644412400735785652621982965925834624527536184506386138659015008 : Rat) / 17062807484224451572906099126415491888579535455371771736655968687055300665)
def q11EdgeS002G025082P05LogH3 : Rat := ((1383782333141147109737588626425082711320245495591 : Rat) / 9643112483272121115100832918894981854035897710237)
def q11EdgeS002G025082P05LogH4 : Rat := ((3911073093531602549923124 : Rat) / 35034703657527631321836891)
def q11EdgeS002G025082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G025082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G025082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G025082P05LogP1 : Rat := ((2036471410577674413225 : Rat) / 353885895530582134564009)
def q11EdgeS002G025082P05LogP2 : Rat := ((4147215806100222953976184522194848054900625 : Rat) / 125235227055482092403906921024610153948518152081)
def q11EdgeS002G025082P05LogP3 : Rat := ((8445686422618948097704637270814187087582469042864001132560765625 : Rat) / 44318980478505069020535322406274004905401390793173433082223295291052729)
def q11EdgeS002G025082P05LogP4 : Rat := ((17199398942367522073718130636541775731031915166827177312800808510751056974078625390625 : Rat) / 15683862095638153876354780460291916499084344681561473542825645220662668793668041613155044630561)
def q11EdgeS002G025082P05LogP5 : Rat := ((35026084225251349107525729346194783856386511073412334026264341196184444492745934641657308488793883291015625 : Rat) / 5550297583093060709592773972954387918915900689785636242088173531906457401657434277108943113207548372237260564212079049)
def q11EdgeS002G025082P05LogP6 : Rat := ((71329619149210045173796665476753222746313910361446409838995954905614777335456091872683294318102635027826848193887833086181640625 : Rat) / 1964172030654113396606550164381691726169249227730156169954183071274218373850069534666902094486157813153178603701344778416967878955801058347441)
theorem q11EdgeS002G025082P05LogH6_exact : hsum (q11EdgeS002G025082P05LogY ^ 2) 6 0 = q11EdgeS002G025082P05LogH6 := by
  have hBridge1 : q11EdgeS002G025082P05LogY = N3.frac (45127280115) (594883094003) := rfl
  have hInt2 : (594883094003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594883094003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (353885895530582134564009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45127280115 : Int) * (45127280115 : Int) * (353885895530582134564009 : Int) = (2036471410577674413225 : Int) * 594883094003 * 594883094003 := rfl
  have hBridge6 : (q11EdgeS002G025082P05LogY * q11EdgeS002G025082P05LogY) = N3.frac (2036471410577674413225) (353885895530582134564009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P05LogY ^ 2) = (q11EdgeS002G025082P05LogY * q11EdgeS002G025082P05LogY) := pow_two q11EdgeS002G025082P05LogY
  have hBridge8 : (q11EdgeS002G025082P05LogY ^ 2) = N3.frac (2036471410577674413225) (353885895530582134564009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G025082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G025082P05LogH5_exact : hsum (q11EdgeS002G025082P05LogY ^ 2) 5 1 = q11EdgeS002G025082P05LogH5 := by
  have hBridge1 : q11EdgeS002G025082P05LogY = N3.frac (45127280115) (594883094003) := rfl
  have hInt2 : (594883094003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594883094003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (353885895530582134564009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45127280115 : Int) * (45127280115 : Int) * (353885895530582134564009 : Int) = (2036471410577674413225 : Int) * 594883094003 * 594883094003 := rfl
  have hBridge6 : (q11EdgeS002G025082P05LogY * q11EdgeS002G025082P05LogY) = N3.frac (2036471410577674413225) (353885895530582134564009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P05LogY ^ 2) = (q11EdgeS002G025082P05LogY * q11EdgeS002G025082P05LogY) := pow_two q11EdgeS002G025082P05LogY
  have hBridge8 : (q11EdgeS002G025082P05LogY ^ 2) = N3.frac (2036471410577674413225) (353885895530582134564009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (353885895530582134564009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2036471410577674413225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 353885895530582134564009 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G025082P05LogY ^ 2) * q11EdgeS002G025082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G025082P05LogY ^ 2) * q11EdgeS002G025082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G025082P05LogY ^ 2) * q11EdgeS002G025082P05LogH6)) = q11EdgeS002G025082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082P05LogY ^ 2) 5 0 q11EdgeS002G025082P05LogH6 q11EdgeS002G025082P05LogH5 q11EdgeS002G025082P05LogH6_exact hBridge32
theorem q11EdgeS002G025082P05LogH4_exact : hsum (q11EdgeS002G025082P05LogY ^ 2) 4 2 = q11EdgeS002G025082P05LogH4 := by
  have hBridge1 : q11EdgeS002G025082P05LogY = N3.frac (45127280115) (594883094003) := rfl
  have hInt2 : (594883094003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594883094003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (353885895530582134564009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45127280115 : Int) * (45127280115 : Int) * (353885895530582134564009 : Int) = (2036471410577674413225 : Int) * 594883094003 * 594883094003 := rfl
  have hBridge6 : (q11EdgeS002G025082P05LogY * q11EdgeS002G025082P05LogY) = N3.frac (2036471410577674413225) (353885895530582134564009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P05LogY ^ 2) = (q11EdgeS002G025082P05LogY * q11EdgeS002G025082P05LogY) := pow_two q11EdgeS002G025082P05LogY
  have hBridge8 : (q11EdgeS002G025082P05LogY ^ 2) = N3.frac (2036471410577674413225) (353885895530582134564009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P05LogH4 = N3.frac (3911073093531602549923124) (35034703657527631321836891) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (353885895530582134564009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3892744850836403480204099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2036471410577674413225 : Int) * (1 : Int) * (3892744850836403480204099 : Int) = (2036471410577674413225 : Int) * 353885895530582134564009 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G025082P05LogY ^ 2) * q11EdgeS002G025082P05LogH5) = N3.frac (2036471410577674413225) (3892744850836403480204099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3892744850836403480204099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35034703657527631321836891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3892744850836403480204099 + (2036471410577674413225 : Int) * 9) * (35034703657527631321836891 : Int) = (3911073093531602549923124 : Int) * 9 * 3892744850836403480204099 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G025082P05LogY ^ 2) * q11EdgeS002G025082P05LogH5)) = N3.frac (3911073093531602549923124) (35034703657527631321836891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35034703657527631321836891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35034703657527631321836891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3911073093531602549923124 : Int) * 35034703657527631321836891 = (3911073093531602549923124 : Int) * 35034703657527631321836891 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G025082P05LogY ^ 2) * q11EdgeS002G025082P05LogH5)) = q11EdgeS002G025082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082P05LogY ^ 2) 4 1 q11EdgeS002G025082P05LogH5 q11EdgeS002G025082P05LogH4 q11EdgeS002G025082P05LogH5_exact hBridge32
theorem q11EdgeS002G025082P05LogH3_exact : hsum (q11EdgeS002G025082P05LogY ^ 2) 3 3 = q11EdgeS002G025082P05LogH3 := by
  have hBridge1 : q11EdgeS002G025082P05LogY = N3.frac (45127280115) (594883094003) := rfl
  have hInt2 : (594883094003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594883094003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (353885895530582134564009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45127280115 : Int) * (45127280115 : Int) * (353885895530582134564009 : Int) = (2036471410577674413225 : Int) * 594883094003 * 594883094003 := rfl
  have hBridge6 : (q11EdgeS002G025082P05LogY * q11EdgeS002G025082P05LogY) = N3.frac (2036471410577674413225) (353885895530582134564009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P05LogY ^ 2) = (q11EdgeS002G025082P05LogY * q11EdgeS002G025082P05LogY) := pow_two q11EdgeS002G025082P05LogY
  have hBridge8 : (q11EdgeS002G025082P05LogY ^ 2) = N3.frac (2036471410577674413225) (353885895530582134564009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P05LogH3 = N3.frac (1383782333141147109737588626425082711320245495591) (9643112483272121115100832918894981854035897710237) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082P05LogH4 = N3.frac (3911073093531602549923124) (35034703657527631321836891) := rfl
  have hInt19 : (353885895530582134564009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35034703657527631321836891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1377587497610303016442976131270711693433699672891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2036471410577674413225 : Int) * (3911073093531602549923124 : Int) * (1377587497610303016442976131270711693433699672891 : Int) = (884976504406299042087499307767288269506546100 : Int) * 353885895530582134564009 * 35034703657527631321836891 := rfl
  have hBridge23 : ((q11EdgeS002G025082P05LogY ^ 2) * q11EdgeS002G025082P05LogH4) = N3.frac (884976504406299042087499307767288269506546100) (1377587497610303016442976131270711693433699672891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1377587497610303016442976131270711693433699672891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9643112483272121115100832918894981854035897710237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1377587497610303016442976131270711693433699672891 + (884976504406299042087499307767288269506546100 : Int) * 7) * (9643112483272121115100832918894981854035897710237 : Int) = (1383782333141147109737588626425082711320245495591 : Int) * 7 * 1377587497610303016442976131270711693433699672891 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G025082P05LogY ^ 2) * q11EdgeS002G025082P05LogH4)) = N3.frac (1383782333141147109737588626425082711320245495591) (9643112483272121115100832918894981854035897710237) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9643112483272121115100832918894981854035897710237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9643112483272121115100832918894981854035897710237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1383782333141147109737588626425082711320245495591 : Int) * 9643112483272121115100832918894981854035897710237 = (1383782333141147109737588626425082711320245495591 : Int) * 9643112483272121115100832918894981854035897710237 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G025082P05LogY ^ 2) * q11EdgeS002G025082P05LogH4)) = q11EdgeS002G025082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082P05LogY ^ 2) 3 2 q11EdgeS002G025082P05LogH4 q11EdgeS002G025082P05LogH3 q11EdgeS002G025082P05LogH4_exact hBridge32
theorem q11EdgeS002G025082P05LogH2_exact : hsum (q11EdgeS002G025082P05LogY ^ 2) 2 4 = q11EdgeS002G025082P05LogH2 := by
  have hBridge1 : q11EdgeS002G025082P05LogY = N3.frac (45127280115) (594883094003) := rfl
  have hInt2 : (594883094003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594883094003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (353885895530582134564009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45127280115 : Int) * (45127280115 : Int) * (353885895530582134564009 : Int) = (2036471410577674413225 : Int) * 594883094003 * 594883094003 := rfl
  have hBridge6 : (q11EdgeS002G025082P05LogY * q11EdgeS002G025082P05LogY) = N3.frac (2036471410577674413225) (353885895530582134564009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P05LogY ^ 2) = (q11EdgeS002G025082P05LogY * q11EdgeS002G025082P05LogY) := pow_two q11EdgeS002G025082P05LogY
  have hBridge8 : (q11EdgeS002G025082P05LogY ^ 2) = N3.frac (2036471410577674413225) (353885895530582134564009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P05LogH2 = N3.frac (3426651662644412400735785652621982965925834624527536184506386138659015008) (17062807484224451572906099126415491888579535455371771736655968687055300665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082P05LogH3 = N3.frac (1383782333141147109737588626425082711320245495591) (9643112483272121115100832918894981854035897710237) := rfl
  have hInt19 : (353885895530582134564009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9643112483272121115100832918894981854035897710237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3412561496844890314581219825283098377715907091074354347331193737411060133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2036471410577674413225 : Int) * (1383782333141147109737588626425082711320245495591 : Int) * (3412561496844890314581219825283098377715907091074354347331193737411060133 : Int) = (2818033159904417230913165467776917641985506690636367435038480249590975 : Int) * 353885895530582134564009 * 9643112483272121115100832918894981854035897710237 := rfl
  have hBridge23 : ((q11EdgeS002G025082P05LogY ^ 2) * q11EdgeS002G025082P05LogH3) = N3.frac (2818033159904417230913165467776917641985506690636367435038480249590975) (3412561496844890314581219825283098377715907091074354347331193737411060133) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3412561496844890314581219825283098377715907091074354347331193737411060133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17062807484224451572906099126415491888579535455371771736655968687055300665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3412561496844890314581219825283098377715907091074354347331193737411060133 + (2818033159904417230913165467776917641985506690636367435038480249590975 : Int) * 5) * (17062807484224451572906099126415491888579535455371771736655968687055300665 : Int) = (3426651662644412400735785652621982965925834624527536184506386138659015008 : Int) * 5 * 3412561496844890314581219825283098377715907091074354347331193737411060133 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G025082P05LogY ^ 2) * q11EdgeS002G025082P05LogH3)) = N3.frac (3426651662644412400735785652621982965925834624527536184506386138659015008) (17062807484224451572906099126415491888579535455371771736655968687055300665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17062807484224451572906099126415491888579535455371771736655968687055300665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17062807484224451572906099126415491888579535455371771736655968687055300665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3426651662644412400735785652621982965925834624527536184506386138659015008 : Int) * 17062807484224451572906099126415491888579535455371771736655968687055300665 = (3426651662644412400735785652621982965925834624527536184506386138659015008 : Int) * 17062807484224451572906099126415491888579535455371771736655968687055300665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G025082P05LogY ^ 2) * q11EdgeS002G025082P05LogH3)) = q11EdgeS002G025082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082P05LogY ^ 2) 2 3 q11EdgeS002G025082P05LogH3 q11EdgeS002G025082P05LogH2 q11EdgeS002G025082P05LogH3_exact hBridge32
theorem q11EdgeS002G025082P05LogH1_exact : hsum (q11EdgeS002G025082P05LogY ^ 2) 1 5 = q11EdgeS002G025082P05LogH1 := by
  have hBridge1 : q11EdgeS002G025082P05LogY = N3.frac (45127280115) (594883094003) := rfl
  have hInt2 : (594883094003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594883094003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (353885895530582134564009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45127280115 : Int) * (45127280115 : Int) * (353885895530582134564009 : Int) = (2036471410577674413225 : Int) * 594883094003 * 594883094003 := rfl
  have hBridge6 : (q11EdgeS002G025082P05LogY * q11EdgeS002G025082P05LogY) = N3.frac (2036471410577674413225) (353885895530582134564009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P05LogY ^ 2) = (q11EdgeS002G025082P05LogY * q11EdgeS002G025082P05LogY) := pow_two q11EdgeS002G025082P05LogY
  have hBridge8 : (q11EdgeS002G025082P05LogY ^ 2) = N3.frac (2036471410577674413225) (353885895530582134564009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P05LogH1 = N3.frac (1211844348251128128382653578661001261459146186931722801127422725786248934163320028970800157761677) (3622972144092413545437954286327432711288483621440700388392724045973076491337317612638815309659591) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082P05LogH2 = N3.frac (3426651662644412400735785652621982965925834624527536184506386138659015008) (17062807484224451572906099126415491888579535455371771736655968687055300665) := rfl
  have hInt19 : (353885895530582134564009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17062807484224451572906099126415491888579535455371771736655968687055300665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1207657381364137848479318095442477570429494540480233462797574681991025497112439204212938436553197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2036471410577674413225 : Int) * (3426651662644412400735785652621982965925834624527536184506386138659015008 : Int) * (1207657381364137848479318095442477570429494540480233462797574681991025497112439204212938436553197 : Int) = (1395655628996759967778494406174563676550548817163112776616014598407812350293608252620573736160 : Int) * 353885895530582134564009 * 17062807484224451572906099126415491888579535455371771736655968687055300665 := rfl
  have hBridge23 : ((q11EdgeS002G025082P05LogY ^ 2) * q11EdgeS002G025082P05LogH2) = N3.frac (1395655628996759967778494406174563676550548817163112776616014598407812350293608252620573736160) (1207657381364137848479318095442477570429494540480233462797574681991025497112439204212938436553197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1207657381364137848479318095442477570429494540480233462797574681991025497112439204212938436553197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3622972144092413545437954286327432711288483621440700388392724045973076491337317612638815309659591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1207657381364137848479318095442477570429494540480233462797574681991025497112439204212938436553197 + (1395655628996759967778494406174563676550548817163112776616014598407812350293608252620573736160 : Int) * 3) * (3622972144092413545437954286327432711288483621440700388392724045973076491337317612638815309659591 : Int) = (1211844348251128128382653578661001261459146186931722801127422725786248934163320028970800157761677 : Int) * 3 * 1207657381364137848479318095442477570429494540480233462797574681991025497112439204212938436553197 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G025082P05LogY ^ 2) * q11EdgeS002G025082P05LogH2)) = N3.frac (1211844348251128128382653578661001261459146186931722801127422725786248934163320028970800157761677) (3622972144092413545437954286327432711288483621440700388392724045973076491337317612638815309659591) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3622972144092413545437954286327432711288483621440700388392724045973076491337317612638815309659591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3622972144092413545437954286327432711288483621440700388392724045973076491337317612638815309659591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1211844348251128128382653578661001261459146186931722801127422725786248934163320028970800157761677 : Int) * 3622972144092413545437954286327432711288483621440700388392724045973076491337317612638815309659591 = (1211844348251128128382653578661001261459146186931722801127422725786248934163320028970800157761677 : Int) * 3622972144092413545437954286327432711288483621440700388392724045973076491337317612638815309659591 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G025082P05LogY ^ 2) * q11EdgeS002G025082P05LogH2)) = q11EdgeS002G025082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082P05LogY ^ 2) 1 4 q11EdgeS002G025082P05LogH2 q11EdgeS002G025082P05LogH1 q11EdgeS002G025082P05LogH2_exact hBridge32
theorem q11EdgeS002G025082P05LogH0_exact : hsum (q11EdgeS002G025082P05LogY ^ 2) 0 6 = q11EdgeS002G025082P05LogH0 := by
  have hBridge1 : q11EdgeS002G025082P05LogY = N3.frac (45127280115) (594883094003) := rfl
  have hInt2 : (594883094003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594883094003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (353885895530582134564009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45127280115 : Int) * (45127280115 : Int) * (353885895530582134564009 : Int) = (2036471410577674413225 : Int) * 594883094003 * 594883094003 := rfl
  have hBridge6 : (q11EdgeS002G025082P05LogY * q11EdgeS002G025082P05LogY) = N3.frac (2036471410577674413225) (353885895530582134564009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P05LogY ^ 2) = (q11EdgeS002G025082P05LogY * q11EdgeS002G025082P05LogY) := pow_two q11EdgeS002G025082P05LogY
  have hBridge8 : (q11EdgeS002G025082P05LogY ^ 2) = N3.frac (2036471410577674413225) (353885895530582134564009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P05LogH0 = N3.frac (428195542687926860440808291433949555431609995239361112703251492383573087600002997650553947650367471924251824841119079548) (427372913898165674638643595917487869756524353113493990640789361956797219927622439337388619716981224662269063444330086773) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082P05LogH1 = N3.frac (1211844348251128128382653578661001261459146186931722801127422725786248934163320028970800157761677) (3622972144092413545437954286327432711288483621440700388392724045973076491337317612638815309659591) := rfl
  have hInt19 : (353885895530582134564009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3622972144092413545437954286327432711288483621440700388392724045973076491337317612638815309659591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (427372913898165674638643595917487869756524353113493990640789361956797219927622439337388619716981224662269063444330086773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2036471410577674413225 : Int) * (1211844348251128128382653578661001261459146186931722801127422725786248934163320028970800157761677 : Int) * (427372913898165674638643595917487869756524353113493990640789361956797219927622439337388619716981224662269063444330086773 : Int) = (822628789761185802164695516461685675085642125867122062462130426775867672380558313165327933386247261982761396788992775 : Int) * 353885895530582134564009 * 3622972144092413545437954286327432711288483621440700388392724045973076491337317612638815309659591 := rfl
  have hBridge23 : ((q11EdgeS002G025082P05LogY ^ 2) * q11EdgeS002G025082P05LogH1) = N3.frac (822628789761185802164695516461685675085642125867122062462130426775867672380558313165327933386247261982761396788992775) (427372913898165674638643595917487869756524353113493990640789361956797219927622439337388619716981224662269063444330086773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (427372913898165674638643595917487869756524353113493990640789361956797219927622439337388619716981224662269063444330086773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (427372913898165674638643595917487869756524353113493990640789361956797219927622439337388619716981224662269063444330086773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 427372913898165674638643595917487869756524353113493990640789361956797219927622439337388619716981224662269063444330086773 + (822628789761185802164695516461685675085642125867122062462130426775867672380558313165327933386247261982761396788992775 : Int) * 1) * (427372913898165674638643595917487869756524353113493990640789361956797219927622439337388619716981224662269063444330086773 : Int) = (428195542687926860440808291433949555431609995239361112703251492383573087600002997650553947650367471924251824841119079548 : Int) * 1 * 427372913898165674638643595917487869756524353113493990640789361956797219927622439337388619716981224662269063444330086773 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G025082P05LogY ^ 2) * q11EdgeS002G025082P05LogH1)) = N3.frac (428195542687926860440808291433949555431609995239361112703251492383573087600002997650553947650367471924251824841119079548) (427372913898165674638643595917487869756524353113493990640789361956797219927622439337388619716981224662269063444330086773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (427372913898165674638643595917487869756524353113493990640789361956797219927622439337388619716981224662269063444330086773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (427372913898165674638643595917487869756524353113493990640789361956797219927622439337388619716981224662269063444330086773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (428195542687926860440808291433949555431609995239361112703251492383573087600002997650553947650367471924251824841119079548 : Int) * 427372913898165674638643595917487869756524353113493990640789361956797219927622439337388619716981224662269063444330086773 = (428195542687926860440808291433949555431609995239361112703251492383573087600002997650553947650367471924251824841119079548 : Int) * 427372913898165674638643595917487869756524353113493990640789361956797219927622439337388619716981224662269063444330086773 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G025082P05LogY ^ 2) * q11EdgeS002G025082P05LogH1)) = q11EdgeS002G025082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082P05LogY ^ 2) 0 5 q11EdgeS002G025082P05LogH1 q11EdgeS002G025082P05LogH0 q11EdgeS002G025082P05LogH1_exact hBridge32
theorem q11EdgeS002G025082P05LogP0_exact : (q11EdgeS002G025082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G025082P05LogP0 := by
  have hBridge1 : q11EdgeS002G025082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G025082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G025082P05LogP1_exact : (q11EdgeS002G025082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G025082P05LogP1 := by
  have hBridge1 : q11EdgeS002G025082P05LogP1 = N3.frac (2036471410577674413225) (353885895530582134564009) := rfl
  have hBridge2 : q11EdgeS002G025082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G025082P05LogY = N3.frac (45127280115) (594883094003) := rfl
  have hInt4 : (594883094003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594883094003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (353885895530582134564009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45127280115 : Int) * (45127280115 : Int) * (353885895530582134564009 : Int) = (2036471410577674413225 : Int) * 594883094003 * 594883094003 := rfl
  have hBridge8 : (q11EdgeS002G025082P05LogY * q11EdgeS002G025082P05LogY) = N3.frac (2036471410577674413225) (353885895530582134564009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P05LogY ^ 2) = (q11EdgeS002G025082P05LogY * q11EdgeS002G025082P05LogY) := pow_two q11EdgeS002G025082P05LogY
  have hBridge10 : (q11EdgeS002G025082P05LogY ^ 2) = N3.frac (2036471410577674413225) (353885895530582134564009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (353885895530582134564009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (353885895530582134564009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2036471410577674413225 : Int) * (353885895530582134564009 : Int) = (2036471410577674413225 : Int) * 1 * 353885895530582134564009 := rfl
  have hBridge15 : (q11EdgeS002G025082P05LogP0 * (q11EdgeS002G025082P05LogY ^ 2)) = N3.frac (2036471410577674413225) (353885895530582134564009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (353885895530582134564009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (353885895530582134564009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2036471410577674413225 : Int) * 353885895530582134564009 = (2036471410577674413225 : Int) * 353885895530582134564009 := rfl
  have hBridge19 : (q11EdgeS002G025082P05LogP0 * (q11EdgeS002G025082P05LogY ^ 2)) = q11EdgeS002G025082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P05LogY ^ 2) 0 q11EdgeS002G025082P05LogP0 q11EdgeS002G025082P05LogP1 q11EdgeS002G025082P05LogP0_exact hBridge19
theorem q11EdgeS002G025082P05LogP2_exact : (q11EdgeS002G025082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G025082P05LogP2 := by
  have hBridge1 : q11EdgeS002G025082P05LogP2 = N3.frac (4147215806100222953976184522194848054900625) (125235227055482092403906921024610153948518152081) := rfl
  have hBridge2 : q11EdgeS002G025082P05LogP1 = N3.frac (2036471410577674413225) (353885895530582134564009) := rfl
  have hBridge3 : q11EdgeS002G025082P05LogY = N3.frac (45127280115) (594883094003) := rfl
  have hInt4 : (594883094003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594883094003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (353885895530582134564009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45127280115 : Int) * (45127280115 : Int) * (353885895530582134564009 : Int) = (2036471410577674413225 : Int) * 594883094003 * 594883094003 := rfl
  have hBridge8 : (q11EdgeS002G025082P05LogY * q11EdgeS002G025082P05LogY) = N3.frac (2036471410577674413225) (353885895530582134564009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P05LogY ^ 2) = (q11EdgeS002G025082P05LogY * q11EdgeS002G025082P05LogY) := pow_two q11EdgeS002G025082P05LogY
  have hBridge10 : (q11EdgeS002G025082P05LogY ^ 2) = N3.frac (2036471410577674413225) (353885895530582134564009) := hBridge9.trans hBridge8
  have hInt11 : (353885895530582134564009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (353885895530582134564009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (125235227055482092403906921024610153948518152081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2036471410577674413225 : Int) * (2036471410577674413225 : Int) * (125235227055482092403906921024610153948518152081 : Int) = (4147215806100222953976184522194848054900625 : Int) * 353885895530582134564009 * 353885895530582134564009 := rfl
  have hBridge15 : (q11EdgeS002G025082P05LogP1 * (q11EdgeS002G025082P05LogY ^ 2)) = N3.frac (4147215806100222953976184522194848054900625) (125235227055482092403906921024610153948518152081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (125235227055482092403906921024610153948518152081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (125235227055482092403906921024610153948518152081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4147215806100222953976184522194848054900625 : Int) * 125235227055482092403906921024610153948518152081 = (4147215806100222953976184522194848054900625 : Int) * 125235227055482092403906921024610153948518152081 := rfl
  have hBridge19 : (q11EdgeS002G025082P05LogP1 * (q11EdgeS002G025082P05LogY ^ 2)) = q11EdgeS002G025082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P05LogY ^ 2) 1 q11EdgeS002G025082P05LogP1 q11EdgeS002G025082P05LogP2 q11EdgeS002G025082P05LogP1_exact hBridge19
theorem q11EdgeS002G025082P05LogP3_exact : (q11EdgeS002G025082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G025082P05LogP3 := by
  have hBridge1 : q11EdgeS002G025082P05LogP3 = N3.frac (8445686422618948097704637270814187087582469042864001132560765625) (44318980478505069020535322406274004905401390793173433082223295291052729) := rfl
  have hBridge2 : q11EdgeS002G025082P05LogP2 = N3.frac (4147215806100222953976184522194848054900625) (125235227055482092403906921024610153948518152081) := rfl
  have hBridge3 : q11EdgeS002G025082P05LogY = N3.frac (45127280115) (594883094003) := rfl
  have hInt4 : (594883094003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594883094003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (353885895530582134564009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45127280115 : Int) * (45127280115 : Int) * (353885895530582134564009 : Int) = (2036471410577674413225 : Int) * 594883094003 * 594883094003 := rfl
  have hBridge8 : (q11EdgeS002G025082P05LogY * q11EdgeS002G025082P05LogY) = N3.frac (2036471410577674413225) (353885895530582134564009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P05LogY ^ 2) = (q11EdgeS002G025082P05LogY * q11EdgeS002G025082P05LogY) := pow_two q11EdgeS002G025082P05LogY
  have hBridge10 : (q11EdgeS002G025082P05LogY ^ 2) = N3.frac (2036471410577674413225) (353885895530582134564009) := hBridge9.trans hBridge8
  have hInt11 : (125235227055482092403906921024610153948518152081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (353885895530582134564009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44318980478505069020535322406274004905401390793173433082223295291052729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4147215806100222953976184522194848054900625 : Int) * (2036471410577674413225 : Int) * (44318980478505069020535322406274004905401390793173433082223295291052729 : Int) = (8445686422618948097704637270814187087582469042864001132560765625 : Int) * 125235227055482092403906921024610153948518152081 * 353885895530582134564009 := rfl
  have hBridge15 : (q11EdgeS002G025082P05LogP2 * (q11EdgeS002G025082P05LogY ^ 2)) = N3.frac (8445686422618948097704637270814187087582469042864001132560765625) (44318980478505069020535322406274004905401390793173433082223295291052729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44318980478505069020535322406274004905401390793173433082223295291052729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44318980478505069020535322406274004905401390793173433082223295291052729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8445686422618948097704637270814187087582469042864001132560765625 : Int) * 44318980478505069020535322406274004905401390793173433082223295291052729 = (8445686422618948097704637270814187087582469042864001132560765625 : Int) * 44318980478505069020535322406274004905401390793173433082223295291052729 := rfl
  have hBridge19 : (q11EdgeS002G025082P05LogP2 * (q11EdgeS002G025082P05LogY ^ 2)) = q11EdgeS002G025082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P05LogY ^ 2) 2 q11EdgeS002G025082P05LogP2 q11EdgeS002G025082P05LogP3 q11EdgeS002G025082P05LogP2_exact hBridge19
theorem q11EdgeS002G025082P05LogP4_exact : (q11EdgeS002G025082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G025082P05LogP4 := by
  have hBridge1 : q11EdgeS002G025082P05LogP4 = N3.frac (17199398942367522073718130636541775731031915166827177312800808510751056974078625390625) (15683862095638153876354780460291916499084344681561473542825645220662668793668041613155044630561) := rfl
  have hBridge2 : q11EdgeS002G025082P05LogP3 = N3.frac (8445686422618948097704637270814187087582469042864001132560765625) (44318980478505069020535322406274004905401390793173433082223295291052729) := rfl
  have hBridge3 : q11EdgeS002G025082P05LogY = N3.frac (45127280115) (594883094003) := rfl
  have hInt4 : (594883094003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594883094003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (353885895530582134564009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45127280115 : Int) * (45127280115 : Int) * (353885895530582134564009 : Int) = (2036471410577674413225 : Int) * 594883094003 * 594883094003 := rfl
  have hBridge8 : (q11EdgeS002G025082P05LogY * q11EdgeS002G025082P05LogY) = N3.frac (2036471410577674413225) (353885895530582134564009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P05LogY ^ 2) = (q11EdgeS002G025082P05LogY * q11EdgeS002G025082P05LogY) := pow_two q11EdgeS002G025082P05LogY
  have hBridge10 : (q11EdgeS002G025082P05LogY ^ 2) = N3.frac (2036471410577674413225) (353885895530582134564009) := hBridge9.trans hBridge8
  have hInt11 : (44318980478505069020535322406274004905401390793173433082223295291052729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (353885895530582134564009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15683862095638153876354780460291916499084344681561473542825645220662668793668041613155044630561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8445686422618948097704637270814187087582469042864001132560765625 : Int) * (2036471410577674413225 : Int) * (15683862095638153876354780460291916499084344681561473542825645220662668793668041613155044630561 : Int) = (17199398942367522073718130636541775731031915166827177312800808510751056974078625390625 : Int) * 44318980478505069020535322406274004905401390793173433082223295291052729 * 353885895530582134564009 := rfl
  have hBridge15 : (q11EdgeS002G025082P05LogP3 * (q11EdgeS002G025082P05LogY ^ 2)) = N3.frac (17199398942367522073718130636541775731031915166827177312800808510751056974078625390625) (15683862095638153876354780460291916499084344681561473542825645220662668793668041613155044630561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15683862095638153876354780460291916499084344681561473542825645220662668793668041613155044630561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15683862095638153876354780460291916499084344681561473542825645220662668793668041613155044630561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17199398942367522073718130636541775731031915166827177312800808510751056974078625390625 : Int) * 15683862095638153876354780460291916499084344681561473542825645220662668793668041613155044630561 = (17199398942367522073718130636541775731031915166827177312800808510751056974078625390625 : Int) * 15683862095638153876354780460291916499084344681561473542825645220662668793668041613155044630561 := rfl
  have hBridge19 : (q11EdgeS002G025082P05LogP3 * (q11EdgeS002G025082P05LogY ^ 2)) = q11EdgeS002G025082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P05LogY ^ 2) 3 q11EdgeS002G025082P05LogP3 q11EdgeS002G025082P05LogP4 q11EdgeS002G025082P05LogP3_exact hBridge19
theorem q11EdgeS002G025082P05LogP5_exact : (q11EdgeS002G025082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G025082P05LogP5 := by
  have hBridge1 : q11EdgeS002G025082P05LogP5 = N3.frac (35026084225251349107525729346194783856386511073412334026264341196184444492745934641657308488793883291015625) (5550297583093060709592773972954387918915900689785636242088173531906457401657434277108943113207548372237260564212079049) := rfl
  have hBridge2 : q11EdgeS002G025082P05LogP4 = N3.frac (17199398942367522073718130636541775731031915166827177312800808510751056974078625390625) (15683862095638153876354780460291916499084344681561473542825645220662668793668041613155044630561) := rfl
  have hBridge3 : q11EdgeS002G025082P05LogY = N3.frac (45127280115) (594883094003) := rfl
  have hInt4 : (594883094003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594883094003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (353885895530582134564009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45127280115 : Int) * (45127280115 : Int) * (353885895530582134564009 : Int) = (2036471410577674413225 : Int) * 594883094003 * 594883094003 := rfl
  have hBridge8 : (q11EdgeS002G025082P05LogY * q11EdgeS002G025082P05LogY) = N3.frac (2036471410577674413225) (353885895530582134564009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P05LogY ^ 2) = (q11EdgeS002G025082P05LogY * q11EdgeS002G025082P05LogY) := pow_two q11EdgeS002G025082P05LogY
  have hBridge10 : (q11EdgeS002G025082P05LogY ^ 2) = N3.frac (2036471410577674413225) (353885895530582134564009) := hBridge9.trans hBridge8
  have hInt11 : (15683862095638153876354780460291916499084344681561473542825645220662668793668041613155044630561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (353885895530582134564009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5550297583093060709592773972954387918915900689785636242088173531906457401657434277108943113207548372237260564212079049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17199398942367522073718130636541775731031915166827177312800808510751056974078625390625 : Int) * (2036471410577674413225 : Int) * (5550297583093060709592773972954387918915900689785636242088173531906457401657434277108943113207548372237260564212079049 : Int) = (35026084225251349107525729346194783856386511073412334026264341196184444492745934641657308488793883291015625 : Int) * 15683862095638153876354780460291916499084344681561473542825645220662668793668041613155044630561 * 353885895530582134564009 := rfl
  have hBridge15 : (q11EdgeS002G025082P05LogP4 * (q11EdgeS002G025082P05LogY ^ 2)) = N3.frac (35026084225251349107525729346194783856386511073412334026264341196184444492745934641657308488793883291015625) (5550297583093060709592773972954387918915900689785636242088173531906457401657434277108943113207548372237260564212079049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5550297583093060709592773972954387918915900689785636242088173531906457401657434277108943113207548372237260564212079049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5550297583093060709592773972954387918915900689785636242088173531906457401657434277108943113207548372237260564212079049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35026084225251349107525729346194783856386511073412334026264341196184444492745934641657308488793883291015625 : Int) * 5550297583093060709592773972954387918915900689785636242088173531906457401657434277108943113207548372237260564212079049 = (35026084225251349107525729346194783856386511073412334026264341196184444492745934641657308488793883291015625 : Int) * 5550297583093060709592773972954387918915900689785636242088173531906457401657434277108943113207548372237260564212079049 := rfl
  have hBridge19 : (q11EdgeS002G025082P05LogP4 * (q11EdgeS002G025082P05LogY ^ 2)) = q11EdgeS002G025082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P05LogY ^ 2) 4 q11EdgeS002G025082P05LogP4 q11EdgeS002G025082P05LogP5 q11EdgeS002G025082P05LogP4_exact hBridge19
theorem q11EdgeS002G025082P05LogP6_exact : (q11EdgeS002G025082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G025082P05LogP6 := by
  have hBridge1 : q11EdgeS002G025082P05LogP6 = N3.frac (71329619149210045173796665476753222746313910361446409838995954905614777335456091872683294318102635027826848193887833086181640625) (1964172030654113396606550164381691726169249227730156169954183071274218373850069534666902094486157813153178603701344778416967878955801058347441) := rfl
  have hBridge2 : q11EdgeS002G025082P05LogP5 = N3.frac (35026084225251349107525729346194783856386511073412334026264341196184444492745934641657308488793883291015625) (5550297583093060709592773972954387918915900689785636242088173531906457401657434277108943113207548372237260564212079049) := rfl
  have hBridge3 : q11EdgeS002G025082P05LogY = N3.frac (45127280115) (594883094003) := rfl
  have hInt4 : (594883094003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594883094003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (353885895530582134564009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45127280115 : Int) * (45127280115 : Int) * (353885895530582134564009 : Int) = (2036471410577674413225 : Int) * 594883094003 * 594883094003 := rfl
  have hBridge8 : (q11EdgeS002G025082P05LogY * q11EdgeS002G025082P05LogY) = N3.frac (2036471410577674413225) (353885895530582134564009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P05LogY ^ 2) = (q11EdgeS002G025082P05LogY * q11EdgeS002G025082P05LogY) := pow_two q11EdgeS002G025082P05LogY
  have hBridge10 : (q11EdgeS002G025082P05LogY ^ 2) = N3.frac (2036471410577674413225) (353885895530582134564009) := hBridge9.trans hBridge8
  have hInt11 : (5550297583093060709592773972954387918915900689785636242088173531906457401657434277108943113207548372237260564212079049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (353885895530582134564009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1964172030654113396606550164381691726169249227730156169954183071274218373850069534666902094486157813153178603701344778416967878955801058347441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35026084225251349107525729346194783856386511073412334026264341196184444492745934641657308488793883291015625 : Int) * (2036471410577674413225 : Int) * (1964172030654113396606550164381691726169249227730156169954183071274218373850069534666902094486157813153178603701344778416967878955801058347441 : Int) = (71329619149210045173796665476753222746313910361446409838995954905614777335456091872683294318102635027826848193887833086181640625 : Int) * 5550297583093060709592773972954387918915900689785636242088173531906457401657434277108943113207548372237260564212079049 * 353885895530582134564009 := rfl
  have hBridge15 : (q11EdgeS002G025082P05LogP5 * (q11EdgeS002G025082P05LogY ^ 2)) = N3.frac (71329619149210045173796665476753222746313910361446409838995954905614777335456091872683294318102635027826848193887833086181640625) (1964172030654113396606550164381691726169249227730156169954183071274218373850069534666902094486157813153178603701344778416967878955801058347441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1964172030654113396606550164381691726169249227730156169954183071274218373850069534666902094486157813153178603701344778416967878955801058347441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1964172030654113396606550164381691726169249227730156169954183071274218373850069534666902094486157813153178603701344778416967878955801058347441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (71329619149210045173796665476753222746313910361446409838995954905614777335456091872683294318102635027826848193887833086181640625 : Int) * 1964172030654113396606550164381691726169249227730156169954183071274218373850069534666902094486157813153178603701344778416967878955801058347441 = (71329619149210045173796665476753222746313910361446409838995954905614777335456091872683294318102635027826848193887833086181640625 : Int) * 1964172030654113396606550164381691726169249227730156169954183071274218373850069534666902094486157813153178603701344778416967878955801058347441 := rfl
  have hBridge19 : (q11EdgeS002G025082P05LogP5 * (q11EdgeS002G025082P05LogY ^ 2)) = q11EdgeS002G025082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P05LogY ^ 2) 5 q11EdgeS002G025082P05LogP5 q11EdgeS002G025082P05LogP6 q11EdgeS002G025082P05LogP5_exact hBridge19
def q11EdgeS002G025082P05LogPositive : QI := ⟨((464630173107 : Rat) / 549755813888), ((116157543277 : Rat) / 137438953472)⟩
theorem q11EdgeS002G025082P05LogPositive_exact : logPos q11EdgeS002G025082P05LogArgument q11EdgeS002G025082P05LogK = q11EdgeS002G025082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G025082P05LogArgument q11EdgeS002G025082P05LogK q11EdgeS002G025082P05LogDown q11EdgeS002G025082P05LogUp q11EdgeS002G025082P05LogY q11EdgeS002G025082P05LogH0 q11EdgeS002G025082P05LogP6 q11EdgeS002G025082P05LogPositive
    q11EdgeS002G025082P05LogDown_exact q11EdgeS002G025082P05LogUp_exact q11EdgeS002G025082P05LogY_exact q11EdgeS002G025082P05LogH0_exact q11EdgeS002G025082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082P05LogDown = N3.frac (320005187059) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G025082P05LogUp = N3.frac (1280020748237) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G025082P05LogY = N3.frac (45127280115) (594883094003) := rfl
  have hBridge7 : q11EdgeS002G025082P05LogH0 = N3.frac (428195542687926860440808291433949555431609995239361112703251492383573087600002997650553947650367471924251824841119079548) (427372913898165674638643595917487869756524353113493990640789361956797219927622439337388619716981224662269063444330086773) := rfl
  have hBridge8 : q11EdgeS002G025082P05LogP6 = N3.frac (71329619149210045173796665476753222746313910361446409838995954905614777335456091872683294318102635027826848193887833086181640625) (1964172030654113396606550164381691726169249227730156169954183071274218373850069534666902094486157813153178603701344778416967878955801058347441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (320005187059 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 320005187058 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G025082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (594883094003 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 594883094002 rfl
  have hInt15 : (0 : Int) * 594883094003 ≤ (45127280115 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45127280115 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G025082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (594883094003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (427372913898165674638643595917487869756524353113493990640789361956797219927622439337388619716981224662269063444330086773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (254236921312818516195328131326596883455982697475773411362140300215067792607012884436635919295639361126150669196232185967143705922319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (45127280115 : Int) * (428195542687926860440808291433949555431609995239361112703251492383573087600002997650553947650367471924251824841119079548 : Int) * (254236921312818516195328131326596883455982697475773411362140300215067792607012884436635919295639361126150669196232185967143705922319 : Int) = (19323300198872515459744868144554396608741983980600465406597714968085291748700768349816234880537178988210110161405096072833563588020 : Int) * 594883094003 * 427372913898165674638643595917487869756524353113493990640789361956797219927622439337388619716981224662269063444330086773 := rfl
  have hBridge21 : (q11EdgeS002G025082P05LogY * q11EdgeS002G025082P05LogH0) = N3.frac (19323300198872515459744868144554396608741983980600465406597714968085291748700768349816234880537178988210110161405096072833563588020) (254236921312818516195328131326596883455982697475773411362140300215067792607012884436635919295639361126150669196232185967143705922319) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (254236921312818516195328131326596883455982697475773411362140300215067792607012884436635919295639361126150669196232185967143705922319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (254236921312818516195328131326596883455982697475773411362140300215067792607012884436635919295639361126150669196232185967143705922319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (19323300198872515459744868144554396608741983980600465406597714968085291748700768349816234880537178988210110161405096072833563588020 : Int) * (254236921312818516195328131326596883455982697475773411362140300215067792607012884436635919295639361126150669196232185967143705922319 : Int) = (38646600397745030919489736289108793217483967961200930813195429936170583497401536699632469761074357976420220322810192145667127176040 : Int) * 1 * 254236921312818516195328131326596883455982697475773411362140300215067792607012884436635919295639361126150669196232185967143705922319 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G025082P05LogY * q11EdgeS002G025082P05LogH0)) = N3.frac (38646600397745030919489736289108793217483967961200930813195429936170583497401536699632469761074357976420220322810192145667127176040) (254236921312818516195328131326596883455982697475773411362140300215067792607012884436635919295639361126150669196232185967143705922319) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (594883094003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1964172030654113396606550164381691726169249227730156169954183071274218373850069534666902094486157813153178603701344778416967878955801058347441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1168452734749674337292116002643409021510908823427733647168724732191892097881400712019337185967006606344295257143915369556534308267095326475067632237496323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45127280115 : Int) * (71329619149210045173796665476753222746313910361446409838995954905614777335456091872683294318102635027826848193887833086181640625 : Int) * (1168452734749674337292116002643409021510908823427733647168724732191892097881400712019337185967006606344295257143915369556534308267095326475067632237496323 : Int) = (3218911703842669689529725981022392703601897416601993033365462507377586443100480379221753939374005526220352998163158074570483832254638671875 : Int) * 594883094003 * 1964172030654113396606550164381691726169249227730156169954183071274218373850069534666902094486157813153178603701344778416967878955801058347441 := rfl
  have hBridge31 : (q11EdgeS002G025082P05LogY * q11EdgeS002G025082P05LogP6) = N3.frac (3218911703842669689529725981022392703601897416601993033365462507377586443100480379221753939374005526220352998163158074570483832254638671875) (1168452734749674337292116002643409021510908823427733647168724732191892097881400712019337185967006606344295257143915369556534308267095326475067632237496323) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (594883094003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (594883094003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (353885895530582134564009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (45127280115 : Int) * (45127280115 : Int) * (353885895530582134564009 : Int) = (2036471410577674413225 : Int) * 594883094003 * 594883094003 := rfl
  have hBridge36 : (q11EdgeS002G025082P05LogY * q11EdgeS002G025082P05LogY) = N3.frac (2036471410577674413225) (353885895530582134564009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G025082P05LogY ^ 2) = (q11EdgeS002G025082P05LogY * q11EdgeS002G025082P05LogY) := pow_two q11EdgeS002G025082P05LogY
  have hBridge38 : (q11EdgeS002G025082P05LogY ^ 2) = N3.frac (2036471410577674413225) (353885895530582134564009) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (353885895530582134564009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (353885895530582134564009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 353885895530582134564009 - (2036471410577674413225 : Int) * 1) * (353885895530582134564009 : Int) = (351849424120004460150784 : Int) * 1 * 353885895530582134564009 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G025082P05LogY ^ 2)) = N3.frac (351849424120004460150784) (353885895530582134564009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1168452734749674337292116002643409021510908823427733647168724732191892097881400712019337185967006606344295257143915369556534308267095326475067632237496323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (353885895530582134564009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1161728757843611470550688461759910433673199234436166890873176187102820885455909079122522963015557446786163592671054882680238647658242350580941429825077248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (351849424120004460150784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3218911703842669689529725981022392703601897416601993033365462507377586443100480379221753939374005526220352998163158074570483832254638671875 : Int) * 353885895530582134564009 * (1161728757843611470550688461759910433673199234436166890873176187102820885455909079122522963015557446786163592671054882680238647658242350580941429825077248 : Int) = (3218911703842669689529725981022392703601897416601993033365462507377586443100480379221753939374005526220352998163158074570483832254638671875 : Int) * 1168452734749674337292116002643409021510908823427733647168724732191892097881400712019337185967006606344295257143915369556534308267095326475067632237496323 * (351849424120004460150784 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G025082P05LogY * q11EdgeS002G025082P05LogP6) / ((1 : Rat) - (q11EdgeS002G025082P05LogY ^ 2))) = N3.frac (3218911703842669689529725981022392703601897416601993033365462507377586443100480379221753939374005526220352998163158074570483832254638671875) (1161728757843611470550688461759910433673199234436166890873176187102820885455909079122522963015557446786163592671054882680238647658242350580941429825077248) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1161728757843611470550688461759910433673199234436166890873176187102820885455909079122522963015557446786163592671054882680238647658242350580941429825077248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (580864378921805735275344230879955216836599617218083445436588093551410442727954539561261481507778723393081796335527441340119323829121175290470714912538624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (3218911703842669689529725981022392703601897416601993033365462507377586443100480379221753939374005526220352998163158074570483832254638671875 : Int) * (580864378921805735275344230879955216836599617218083445436588093551410442727954539561261481507778723393081796335527441340119323829121175290470714912538624 : Int) = (3218911703842669689529725981022392703601897416601993033365462507377586443100480379221753939374005526220352998163158074570483832254638671875 : Int) * 1 * 1161728757843611470550688461759910433673199234436166890873176187102820885455909079122522963015557446786163592671054882680238647658242350580941429825077248 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G025082P05LogY * q11EdgeS002G025082P05LogP6) / ((1 : Rat) - (q11EdgeS002G025082P05LogY ^ 2)))) = N3.frac (3218911703842669689529725981022392703601897416601993033365462507377586443100480379221753939374005526220352998163158074570483832254638671875) (580864378921805735275344230879955216836599617218083445436588093551410442727954539561261481507778723393081796335527441340119323829121175290470714912538624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS002G025082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G025082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS002G025082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G025082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1280020748237 : Int) * 274877906944 - (320005187059 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS002G025082P05LogUp - q11EdgeS002G025082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1280020748236 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (320005187059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1280020748236 : Int) = (1 : Int) * 1099511627776 * (320005187059 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G025082P05LogUp - q11EdgeS002G025082P05LogDown) / q11EdgeS002G025082P05LogDown) = N3.frac (1) (1280020748236) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (254236921312818516195328131326596883455982697475773411362140300215067792607012884436635919295639361126150669196232185967143705922319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (580864378921805735275344230879955216836599617218083445436588093551410442727954539561261481507778723393081796335527441340119323829121175290470714912538624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (44726557176979041616201505777756551696418170525792425298617283203458604090052499546217134076098961701267298317835612983189187934842330497366245048265474048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((38646600397745030919489736289108793217483967961200930813195429936170583497401536699632469761074357976420220322810192145667127176040 : Int) * 580864378921805735275344230879955216836599617218083445436588093551410442727954539561261481507778723393081796335527441340119323829121175290470714912538624 - (3218911703842669689529725981022392703601897416601993033365462507377586443100480379221753939374005526220352998163158074570483832254638671875 : Int) * 254236921312818516195328131326596883455982697475773411362140300215067792607012884436635919295639361126150669196232185967143705922319) * (44726557176979041616201505777756551696418170525792425298617283203458604090052499546217134076098961701267298317835612983189187934842330497366245048265474048 : Int) = (6798892047071014366438364481826447405093504207919726786515414097171718941886672542077218050017400183464018087471829749728497479186286847727055014078273305 : Int) * 254236921312818516195328131326596883455982697475773411362140300215067792607012884436635919295639361126150669196232185967143705922319 * 580864378921805735275344230879955216836599617218083445436588093551410442727954539561261481507778723393081796335527441340119323829121175290470714912538624 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G025082P05LogY * q11EdgeS002G025082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G025082P05LogY * q11EdgeS002G025082P05LogP6) / ((1 : Rat) - (q11EdgeS002G025082P05LogY ^ 2))))) = N3.frac (6798892047071014366438364481826447405093504207919726786515414097171718941886672542077218050017400183464018087471829749728497479186286847727055014078273305) (44726557176979041616201505777756551696418170525792425298617283203458604090052499546217134076098961701267298317835612983189187934842330497366245048265474048) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G025082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (44726557176979041616201505777756551696418170525792425298617283203458604090052499546217134076098961701267298317835612983189187934842330497366245048265474048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (21327284420480271156407120598676944587906918776413166665371553041199972195650338910206381834077339983590745123784834376902193038388409851725695156224000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((6798892047071014366438364481826447405093504207919726786515414097171718941886672542077218050017400183464018087471829749728497479186286847727055014078273305 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 44726557176979041616201505777756551696418170525792425298617283203458604090052499546217134076098961701267298317835612983189187934842330497366245048265474048) * (21327284420480271156407120598676944587906918776413166665371553041199972195650338910206381834077339983590745123784834376902193038388409851725695156224000000000000000000000 : Int) = (18024911427711116733280063634176340033024397270384641834878230577401890697129999964830519100536397037379100740827025733090198719180109135736807433094772396019382288439533 : Int) * 44726557176979041616201505777756551696418170525792425298617283203458604090052499546217134076098961701267298317835612983189187934842330497366245048265474048 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G025082P05LogY * q11EdgeS002G025082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G025082P05LogY * q11EdgeS002G025082P05LogP6) / ((1 : Rat) - (q11EdgeS002G025082P05LogY ^ 2))))) + ((q11EdgeS002G025082P05LogK : Rat) * L2.lo)) = N3.frac (18024911427711116733280063634176340033024397270384641834878230577401890697129999964830519100536397037379100740827025733090198719180109135736807433094772396019382288439533) (21327284420480271156407120598676944587906918776413166665371553041199972195650338910206381834077339983590745123784834376902193038388409851725695156224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (254236921312818516195328131326596883455982697475773411362140300215067792607012884436635919295639361126150669196232185967143705922319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (580864378921805735275344230879955216836599617218083445436588093551410442727954539561261481507778723393081796335527441340119323829121175290470714912538624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (44726557176979041616201505777756551696418170525792425298617283203458604090052499546217134076098961701267298317835612983189187934842330497366245048265474048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((38646600397745030919489736289108793217483967961200930813195429936170583497401536699632469761074357976420220322810192145667127176040 : Int) * 580864378921805735275344230879955216836599617218083445436588093551410442727954539561261481507778723393081796335527441340119323829121175290470714912538624 + (3218911703842669689529725981022392703601897416601993033365462507377586443100480379221753939374005526220352998163158074570483832254638671875 : Int) * 254236921312818516195328131326596883455982697475773411362140300215067792607012884436635919295639361126150669196232185967143705922319) * (44726557176979041616201505777756551696418170525792425298617283203458604090052499546217134076098961701267298317835612983189187934842330497366245048265474048 : Int) = (6798892047071510078840756252958634982894581656396081478717570804098857223112808690389455523995800333570681684322867684090214605529770702237222228433742055 : Int) * 254236921312818516195328131326596883455982697475773411362140300215067792607012884436635919295639361126150669196232185967143705922319 * 580864378921805735275344230879955216836599617218083445436588093551410442727954539561261481507778723393081796335527441340119323829121175290470714912538624 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G025082P05LogY * q11EdgeS002G025082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G025082P05LogY * q11EdgeS002G025082P05LogP6) / ((1 : Rat) - (q11EdgeS002G025082P05LogY ^ 2))))) = N3.frac (6798892047071510078840756252958634982894581656396081478717570804098857223112808690389455523995800333570681684322867684090214605529770702237222228433742055) (44726557176979041616201505777756551696418170525792425298617283203458604090052499546217134076098961701267298317835612983189187934842330497366245048265474048) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (44726557176979041616201505777756551696418170525792425298617283203458604090052499546217134076098961701267298317835612983189187934842330497366245048265474048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1280020748236 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (44726557176979041616201505777756551696418170525792425298617283203458604090052499546217134076098961701267298317835612983189187934842330497366245048265474048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((6798892047071510078840756252958634982894581656396081478717570804098857223112808690389455523995800333570681684322867684090214605529770702237222228433742055 : Int) * 1280020748236 + (1 : Int) * 44726557176979041616201505777756551696418170525792425298617283203458604090052499546217134076098961701267298317835612983189187934842330497366245048265474048) * (44726557176979041616201505777756551696418170525792425298617283203458604090052499546217134076098961701267298317835612983189187934842330497366245048265474048 : Int) = (6798892047106452135239933242163184764399750511097488491235980677830273139976403504330896513400791650614959009489176511436337224574617817356217480321083623 : Int) * 44726557176979041616201505777756551696418170525792425298617283203458604090052499546217134076098961701267298317835612983189187934842330497366245048265474048 * 1280020748236 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G025082P05LogY * q11EdgeS002G025082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G025082P05LogY * q11EdgeS002G025082P05LogP6) / ((1 : Rat) - (q11EdgeS002G025082P05LogY ^ 2))))) + ((q11EdgeS002G025082P05LogUp - q11EdgeS002G025082P05LogDown) / q11EdgeS002G025082P05LogDown)) = N3.frac (6798892047106452135239933242163184764399750511097488491235980677830273139976403504330896513400791650614959009489176511436337224574617817356217480321083623) (44726557176979041616201505777756551696418170525792425298617283203458604090052499546217134076098961701267298317835612983189187934842330497366245048265474048) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G025082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (44726557176979041616201505777756551696418170525792425298617283203458604090052499546217134076098961701267298317835612983189187934842330497366245048265474048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (21327284420480271156407120598676944587906918776413166665371553041199972195650338910206381834077339983590745123784834376902193038388409851725695156224000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((6798892047106452135239933242163184764399750511097488491235980677830273139976403504330896513400791650614959009489176511436337224574617817356217480321083623 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 44726557176979041616201505777756551696418170525792425298617283203458604090052499546217134076098961701267298317835612983189187934842330497366245048265474048) * (21327284420480271156407120598676944587906918776413166665371553041199972195650338910206381834077339983590745123784834376902193038388409851725695156224000000000000000000000 : Int) = (18024911427728014778269790329005191924028219505947690319879310494920671702697716680384344987965369265761763540706789204411832555786214264317068498662577041794875073439507 : Int) * 44726557176979041616201505777756551696418170525792425298617283203458604090052499546217134076098961701267298317835612983189187934842330497366245048265474048 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G025082P05LogY * q11EdgeS002G025082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G025082P05LogY * q11EdgeS002G025082P05LogP6) / ((1 : Rat) - (q11EdgeS002G025082P05LogY ^ 2))))) + ((q11EdgeS002G025082P05LogUp - q11EdgeS002G025082P05LogDown) / q11EdgeS002G025082P05LogDown)) + ((q11EdgeS002G025082P05LogK : Rat) * L2.hi)) = N3.frac (18024911427728014778269790329005191924028219505947690319879310494920671702697716680384344987965369265761763540706789204411832555786214264317068498662577041794875073439507) (21327284420480271156407120598676944587906918776413166665371553041199972195650338910206381834077339983590745123784834376902193038388409851725695156224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (21327284420480271156407120598676944587906918776413166665371553041199972195650338910206381834077339983590745123784834376902193038388409851725695156224000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (929260346214 : Int) * 21327284420480271156407120598676944587906918776413166665371553041199972195650338910206381834077339983590745123784834376902193038388409851725695156224000000000000000000000 ≤ (18024911427711116733280063634176340033024397270384641834878230577401890697129999964830519100536397037379100740827025733090198719180109135736807433094772396019382288439533 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20928986340035366240701336638651739306232228926457448893458432804229992228808966866844044899198079735283085119863232688357776535757787646952353487566722808174875779268608 rfl
  have hInt114 : (18024911427711116733280063634176340033024397270384641834878230577401890697129999964830519100536397037379100740827025733090198719180109135736807433094772396019382288439533 : Int) * 1099511627776 < ((929260346214 : Int)+1) * 21327284420480271156407120598676944587906918776413166665371553041199972195650338910206381834077339983590745123784834376902193038388409851725695156224000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 398298080444904915705783960025205281674689849955717771913120236969979966841372043362336934879260248307660003921601688544416502630622204773341668657277191825124220731391 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G025082P05LogY * q11EdgeS002G025082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G025082P05LogY * q11EdgeS002G025082P05LogP6) / ((1 : Rat) - (q11EdgeS002G025082P05LogY ^ 2))))) + ((q11EdgeS002G025082P05LogK : Rat) * L2.lo))) = N3.frac (929260346214) 1099511627776 := root129_rdn_cert (929260346214 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (21327284420480271156407120598676944587906918776413166665371553041199972195650338910206381834077339983590745123784834376902193038388409851725695156224000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((929260346216 : Int)-1) * 21327284420480271156407120598676944587906918776413166665371553041199972195650338910206381834077339983590745123784834376902193038388409851725695156224000000000000000000000 < (18024911427728014778269790329005191924028219505947690319879310494920671702697716680384344987965369265761763540706789204411832555786214264317068498662577041794875073439507 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18181298872441574512925560446803111579996065770392383457025602246060344947390106788154653476840342664812811430792312042074248762034001860719810106729876692039884636946431 rfl
  have hInt118 : (18024911427728014778269790329005191924028219505947690319879310494920671702697716680384344987965369265761763540706789204411832555786214264317068498662577041794875073439507 : Int) * 1099511627776 ≤ (929260346216 : Int) * 21327284420480271156407120598676944587906918776413166665371553041199972195650338910206381834077339983590745123784834376902193038388409851725695156224000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3145985548038696643481560151873833007910853006020783208345950795139627248260232122051728357236997318777933692992522334827944276354407991005885049494123307960115363053568 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G025082P05LogY * q11EdgeS002G025082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G025082P05LogY * q11EdgeS002G025082P05LogP6) / ((1 : Rat) - (q11EdgeS002G025082P05LogY ^ 2))))) + ((q11EdgeS002G025082P05LogUp - q11EdgeS002G025082P05LogDown) / q11EdgeS002G025082P05LogDown)) + ((q11EdgeS002G025082P05LogK : Rat) * L2.hi))) = N3.frac (929260346216) 1099511627776 := root129_rup_cert (929260346216 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G025082P05LogPositive.lo = N3.frac (464630173107) (549755813888) := rfl
  have hBridge121 : q11EdgeS002G025082P05LogPositive.hi = N3.frac (116157543277) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (929260346214 : Int) * 549755813888 = (464630173107 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G025082P05LogY * q11EdgeS002G025082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G025082P05LogY * q11EdgeS002G025082P05LogP6) / ((1 : Rat) - (q11EdgeS002G025082P05LogY ^ 2))))) + ((q11EdgeS002G025082P05LogK : Rat) * L2.lo))) = q11EdgeS002G025082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (929260346216 : Int) * 137438953472 = (116157543277 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G025082P05LogY * q11EdgeS002G025082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G025082P05LogY * q11EdgeS002G025082P05LogP6) / ((1 : Rat) - (q11EdgeS002G025082P05LogY ^ 2))))) + ((q11EdgeS002G025082P05LogUp - q11EdgeS002G025082P05LogDown) / q11EdgeS002G025082P05LogDown)) + ((q11EdgeS002G025082P05LogK : Rat) * L2.hi))) = q11EdgeS002G025082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G025082P05LogValue : QI := ⟨((464630173107 : Rat) / 549755813888), ((116157543277 : Rat) / 137438953472)⟩
theorem q11EdgeS002G025082P05LogValue_exact : logI q11EdgeS002G025082P05LogArgument = q11EdgeS002G025082P05LogValue := by
  refine q11LogI082_exact q11EdgeS002G025082P05LogArgument q11EdgeS002G025082P05LogK q11EdgeS002G025082P05LogPositive q11EdgeS002G025082P05LogValue q11EdgeS002G025082P05LogK_exact q11EdgeS002G025082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082P05LogArgument = N3.frac (14744179874666744414046335039168407687258969) (6332474390182284292029056461493812506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6332474390182284292029056461493812506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6332474390182284292029056461493812506249999 rfl
  have hInt7 : (0 : Int) * 6332474390182284292029056461493812506250000 < (14744179874666744414046335039168407687258969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14744179874666744414046335039168407687258968 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G025082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G025082P05LogPositive.lo = N3.frac (464630173107) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G025082P05LogPositive.hi = N3.frac (116157543277) (137438953472) := rfl
  have hBridge11 : q11EdgeS002G025082P05LogValue.lo = N3.frac (464630173107) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G025082P05LogValue.hi = N3.frac (116157543277) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (464630173107 : Int) * 549755813888 = (464630173107 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G025082P05LogPositive.lo = q11EdgeS002G025082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (116157543277 : Int) * 137438953472 = (116157543277 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS002G025082P05LogPositive.hi = q11EdgeS002G025082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G025082P05AtanMagnitude : Rat := ((3811644873450407723813 : Rat) / 464266338825000000000)
def q11EdgeS002G025082P05AtanReduced : Rat := ((464266338825000000000 : Rat) / 3811644873450407723813)
def q11EdgeS002G025082P05AtanRatio : Rat := ((464266338825000000000 : Rat) / 3811644873450407723813)
def q11EdgeS002G025082P05AtanDown : Rat := ((66961411001 : Rat) / 549755813888)
def q11EdgeS002G025082P05AtanUp : Rat := ((133922822003 : Rat) / 1099511627776)
def q11EdgeS002G025082P05AtanIndex : Nat := 0
theorem q11EdgeS002G025082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G025082P05AtanArgument = q11EdgeS002G025082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS002G025082P05AtanArgument = N3.frac (3811644873450407723813) (464266338825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (464266338825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 464266338824999999999 rfl
  have hInt5 : (0 : Int) * 464266338825000000000 ≤ (3811644873450407723813 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3811644873450407723813 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G025082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G025082P05AtanMagnitude = N3.frac (3811644873450407723813) (464266338825000000000) := rfl
  have hInt8 : (464266338825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (464266338825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3811644873450407723813 : Int) * 464266338825000000000 = (3811644873450407723813 : Int) * 464266338825000000000 := rfl
  have hBridge11 : q11EdgeS002G025082P05AtanArgument = q11EdgeS002G025082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G025082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS002G025082P05AtanMagnitude = q11EdgeS002G025082P05AtanReduced := by
  have hBridge1 : q11EdgeS002G025082P05AtanMagnitude = N3.frac (3811644873450407723813) (464266338825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (464266338825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 464266338824999999999 rfl
  have hInt5 : (1 : Int) * 464266338825000000000 < (3811644873450407723813 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3347378534625407723812 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G025082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (464266338825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3811644873450407723813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3811644873450407723813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 464266338825000000000 * (3811644873450407723813 : Int) = (464266338825000000000 : Int) * 1 * (3811644873450407723813 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G025082P05AtanMagnitude) = N3.frac (464266338825000000000) (3811644873450407723813) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G025082P05AtanReduced = N3.frac (464266338825000000000) (3811644873450407723813) := rfl
  have hInt14 : (3811644873450407723813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3811644873450407723813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (464266338825000000000 : Int) * 3811644873450407723813 = (464266338825000000000 : Int) * 3811644873450407723813 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G025082P05AtanMagnitude) = q11EdgeS002G025082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G025082P05AtanIndex_exact : atIdx q11EdgeS002G025082P05AtanReduced = q11EdgeS002G025082P05AtanIndex := by
  have hBridge1 : q11EdgeS002G025082P05AtanReduced = N3.frac (464266338825000000000) (3811644873450407723813) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3811644873450407723813 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3811644873450407723812 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (464266338825000000000 : Int) * 8 < (1 : Int) * 3811644873450407723813 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97514162850407723812 rfl
  have hBridge13 : q11EdgeS002G025082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G025082P05AtanIndex]
theorem q11EdgeS002G025082P05AtanRatio_exact : (q11EdgeS002G025082P05AtanReduced - (q11EdgeS002G025082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS002G025082P05AtanReduced * ((q11EdgeS002G025082P05AtanIndex : Rat) / 4)) = q11EdgeS002G025082P05AtanRatio := by
  have hBridge1 : q11EdgeS002G025082P05AtanReduced = N3.frac (464266338825000000000) (3811644873450407723813) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G025082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G025082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G025082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G025082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3811644873450407723813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3811644873450407723813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((464266338825000000000 : Int) * 1 - (0 : Int) * 3811644873450407723813) * (3811644873450407723813 : Int) = (464266338825000000000 : Int) * 3811644873450407723813 * 1 := rfl
  have hBridge16 : (q11EdgeS002G025082P05AtanReduced - ((q11EdgeS002G025082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (464266338825000000000) (3811644873450407723813) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3811644873450407723813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (464266338825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3811644873450407723813 * 1 := rfl
  have hBridge22 : (q11EdgeS002G025082P05AtanReduced * ((q11EdgeS002G025082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G025082P05AtanReduced * ((q11EdgeS002G025082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3811644873450407723813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3811644873450407723813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (464266338825000000000 : Int) * 1 * (3811644873450407723813 : Int) = (464266338825000000000 : Int) * 3811644873450407723813 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G025082P05AtanReduced - ((q11EdgeS002G025082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G025082P05AtanReduced * ((q11EdgeS002G025082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (464266338825000000000) (3811644873450407723813) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G025082P05AtanRatio = N3.frac (464266338825000000000) (3811644873450407723813) := rfl
  have hInt35 : (3811644873450407723813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3811644873450407723813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (464266338825000000000 : Int) * 3811644873450407723813 = (464266338825000000000 : Int) * 3811644873450407723813 := rfl
  have hBridge38 : ((q11EdgeS002G025082P05AtanReduced - ((q11EdgeS002G025082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G025082P05AtanReduced * ((q11EdgeS002G025082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G025082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G025082P05AtanDown_exact : rdn q11EdgeS002G025082P05AtanRatio = q11EdgeS002G025082P05AtanDown := by
  have hBridge1 : q11EdgeS002G025082P05AtanRatio = N3.frac (464266338825000000000) (3811644873450407723813) := rfl
  have hInt2 : 0 < (3811644873450407723813 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (133922822002 : Int) * 3811644873450407723813 ≤ (464266338825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1144928032665624266374 rfl
  have hInt4 : (464266338825000000000 : Int) * 1099511627776 < ((133922822002 : Int)+1) * 3811644873450407723813 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2666716840784783457438 rfl
  have hBridge5 : (rdn q11EdgeS002G025082P05AtanRatio) = N3.frac (133922822002) 1099511627776 := root129_rdn_cert (133922822002 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G025082P05AtanDown = N3.frac (66961411001) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (133922822002 : Int) * 549755813888 = (66961411001 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G025082P05AtanRatio) = q11EdgeS002G025082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G025082P05AtanUp_exact : rup q11EdgeS002G025082P05AtanRatio = q11EdgeS002G025082P05AtanUp := by
  have hBridge1 : q11EdgeS002G025082P05AtanRatio = N3.frac (464266338825000000000) (3811644873450407723813) := rfl
  have hInt2 : 0 < (3811644873450407723813 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((133922822003 : Int)-1) * 3811644873450407723813 < (464266338825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1144928032665624266373 rfl
  have hInt4 : (464266338825000000000 : Int) * 1099511627776 ≤ (133922822003 : Int) * 3811644873450407723813 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2666716840784783457439 rfl
  have hBridge5 : (rup q11EdgeS002G025082P05AtanRatio) = N3.frac (133922822003) 1099511627776 := root129_rup_cert (133922822003 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G025082P05AtanUp = N3.frac (133922822003) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (133922822003 : Int) * 1099511627776 = (133922822003 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G025082P05AtanRatio) = q11EdgeS002G025082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G025082P05AtanH0 : Rat := ((8694958948195166390617461268686060612025685583528898924316009348668704400328800372714579835466905416177008498828037732597 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS002G025082P05AtanH1 : Rat := ((9552088401457856262271590197509547817085779771088549047695918795980480968402698618241674795997563 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS002G025082P05AtanH2 : Rat := ((18931214519847609731347876098123577258869906939720221252352670707312599317 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G025082P05AtanH3 : Rat := ((8939961072516049765531347906925813943341123151839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G025082P05AtanH4 : Rat := ((3284191528871026636043975 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G025082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G025082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G025082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G025082P05AtanP1 : Rat := ((4483830563244843822001 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G025082P05AtanP2 : Rat := ((20104736519888573393559579730298057371644001 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G025082P05AtanP3 : Rat := ((90146232073861163266363673016472253001778286385181452685583466001 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G025082P05AtanP4 : Rat := ((404200430534141305272407646687773037357419672898566228540517743668190790131377479288001 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G025082P05AtanP5 : Rat := ((1812366244105707177807563305915041643972871482941881240217448536292118008153265777546072897918294381059110001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G025082P05AtanP6 : Rat := ((8126343157114435124654466367290525492168327464791336417445611391114095512914581611750605673076362957818482844940315757944322932001 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G025082P05AtanH6_exact : hsum (-q11EdgeS002G025082P05AtanDown ^ 2) 6 0 = q11EdgeS002G025082P05AtanH6 := by
  have hBridge1 : q11EdgeS002G025082P05AtanDown = N3.frac (66961411001) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66961411001 : Int) * (66961411001 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4483830563244843822001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G025082P05AtanDown * q11EdgeS002G025082P05AtanDown) = N3.frac (4483830563244843822001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P05AtanDown ^ 2) = (q11EdgeS002G025082P05AtanDown * q11EdgeS002G025082P05AtanDown) := pow_two q11EdgeS002G025082P05AtanDown
  have hBridge8 : (q11EdgeS002G025082P05AtanDown ^ 2) = N3.frac (4483830563244843822001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P05AtanDown ^ 2)) = N3.frac (-4483830563244843822001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4483830563244843822001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G025082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G025082P05AtanH5_exact : hsum (-q11EdgeS002G025082P05AtanDown ^ 2) 5 1 = q11EdgeS002G025082P05AtanH5 := by
  have hBridge1 : q11EdgeS002G025082P05AtanDown = N3.frac (66961411001) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66961411001 : Int) * (66961411001 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4483830563244843822001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G025082P05AtanDown * q11EdgeS002G025082P05AtanDown) = N3.frac (4483830563244843822001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P05AtanDown ^ 2) = (q11EdgeS002G025082P05AtanDown * q11EdgeS002G025082P05AtanDown) := pow_two q11EdgeS002G025082P05AtanDown
  have hBridge8 : (q11EdgeS002G025082P05AtanDown ^ 2) = N3.frac (4483830563244843822001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P05AtanDown ^ 2)) = N3.frac (-4483830563244843822001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4483830563244843822001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4483830563244843822001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G025082P05AtanDown ^ 2)) * q11EdgeS002G025082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G025082P05AtanDown ^ 2)) * q11EdgeS002G025082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G025082P05AtanDown ^ 2)) * q11EdgeS002G025082P05AtanH6)) = q11EdgeS002G025082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082P05AtanDown ^ 2) 5 0 q11EdgeS002G025082P05AtanH6 q11EdgeS002G025082P05AtanH5 q11EdgeS002G025082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5157cfb6cca2064d : q11EdgeS002G025082P05AtanH4 = N3.frac (3284191528871026636043975) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G025082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P05AtanH4_exact : hsum (-q11EdgeS002G025082P05AtanDown ^ 2) 4 2 = q11EdgeS002G025082P05AtanH4 := by
  have hBridge1 : q11EdgeS002G025082P05AtanDown = N3.frac (66961411001) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66961411001 : Int) * (66961411001 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4483830563244843822001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G025082P05AtanDown * q11EdgeS002G025082P05AtanDown) = N3.frac (4483830563244843822001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P05AtanDown ^ 2) = (q11EdgeS002G025082P05AtanDown * q11EdgeS002G025082P05AtanDown) := pow_two q11EdgeS002G025082P05AtanDown
  have hBridge8 : (q11EdgeS002G025082P05AtanDown ^ 2) = N3.frac (4483830563244843822001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P05AtanDown ^ 2)) = N3.frac (-4483830563244843822001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4483830563244843822001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P05AtanH4 = N3.frac (3284191528871026636043975) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5157cfb6cca2064d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4483830563244843822001 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-4483830563244843822001 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G025082P05AtanDown ^ 2)) * q11EdgeS002G025082P05AtanH5) = N3.frac (-4483830563244843822001) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-4483830563244843822001 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3284191528871026636043975 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G025082P05AtanDown ^ 2)) * q11EdgeS002G025082P05AtanH5)) = N3.frac (3284191528871026636043975) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3284191528871026636043975 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3284191528871026636043975 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G025082P05AtanDown ^ 2)) * q11EdgeS002G025082P05AtanH5)) = q11EdgeS002G025082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082P05AtanDown ^ 2) 4 1 q11EdgeS002G025082P05AtanH5 q11EdgeS002G025082P05AtanH4 q11EdgeS002G025082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_15d3e1a71f780fd8 : q11EdgeS002G025082P05AtanH3 = N3.frac (8939961072516049765531347906925813943341123151839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G025082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P05AtanH3_exact : hsum (-q11EdgeS002G025082P05AtanDown ^ 2) 3 3 = q11EdgeS002G025082P05AtanH3 := by
  have hBridge1 : q11EdgeS002G025082P05AtanDown = N3.frac (66961411001) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66961411001 : Int) * (66961411001 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4483830563244843822001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G025082P05AtanDown * q11EdgeS002G025082P05AtanDown) = N3.frac (4483830563244843822001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P05AtanDown ^ 2) = (q11EdgeS002G025082P05AtanDown * q11EdgeS002G025082P05AtanDown) := pow_two q11EdgeS002G025082P05AtanDown
  have hBridge8 : (q11EdgeS002G025082P05AtanDown ^ 2) = N3.frac (4483830563244843822001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P05AtanDown ^ 2)) = N3.frac (-4483830563244843822001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4483830563244843822001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P05AtanH3 = N3.frac (8939961072516049765531347906925813943341123151839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_15d3e1a71f780fd8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082P05AtanH4 = N3.frac (3284191528871026636043975) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5157cfb6cca2064d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4483830563244843822001 : Int) * (3284191528871026636043975 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-14725758352701720121993142215169605825708493975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082P05AtanDown ^ 2)) * q11EdgeS002G025082P05AtanH4) = N3.frac (-14725758352701720121993142215169605825708493975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-14725758352701720121993142215169605825708493975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8939961072516049765531347906925813943341123151839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G025082P05AtanDown ^ 2)) * q11EdgeS002G025082P05AtanH4)) = N3.frac (8939961072516049765531347906925813943341123151839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8939961072516049765531347906925813943341123151839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8939961072516049765531347906925813943341123151839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G025082P05AtanDown ^ 2)) * q11EdgeS002G025082P05AtanH4)) = q11EdgeS002G025082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082P05AtanDown ^ 2) 3 2 q11EdgeS002G025082P05AtanH4 q11EdgeS002G025082P05AtanH3 q11EdgeS002G025082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1582452ef42c1317 : q11EdgeS002G025082P05AtanH2 = N3.frac (18931214519847609731347876098123577258869906939720221252352670707312599317) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G025082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P05AtanH2_exact : hsum (-q11EdgeS002G025082P05AtanDown ^ 2) 2 4 = q11EdgeS002G025082P05AtanH2 := by
  have hBridge1 : q11EdgeS002G025082P05AtanDown = N3.frac (66961411001) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66961411001 : Int) * (66961411001 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4483830563244843822001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G025082P05AtanDown * q11EdgeS002G025082P05AtanDown) = N3.frac (4483830563244843822001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P05AtanDown ^ 2) = (q11EdgeS002G025082P05AtanDown * q11EdgeS002G025082P05AtanDown) := pow_two q11EdgeS002G025082P05AtanDown
  have hBridge8 : (q11EdgeS002G025082P05AtanDown ^ 2) = N3.frac (4483830563244843822001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P05AtanDown ^ 2)) = N3.frac (-4483830563244843822001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4483830563244843822001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P05AtanH2 = N3.frac (18931214519847609731347876098123577258869906939720221252352670707312599317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1582452ef42c1317
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082P05AtanH3 = N3.frac (8939961072516049765531347906925813943341123151839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_15d3e1a71f780fd8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4483830563244843822001 : Int) * (8939961072516049765531347906925813943341123151839 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-40085270691166617484253430421667459064913426227218055711569288211809839 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082P05AtanDown ^ 2)) * q11EdgeS002G025082P05AtanH3) = N3.frac (-40085270691166617484253430421667459064913426227218055711569288211809839) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-40085270691166617484253430421667459064913426227218055711569288211809839 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (18931214519847609731347876098123577258869906939720221252352670707312599317 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G025082P05AtanDown ^ 2)) * q11EdgeS002G025082P05AtanH3)) = N3.frac (18931214519847609731347876098123577258869906939720221252352670707312599317) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (18931214519847609731347876098123577258869906939720221252352670707312599317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (18931214519847609731347876098123577258869906939720221252352670707312599317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G025082P05AtanDown ^ 2)) * q11EdgeS002G025082P05AtanH3)) = q11EdgeS002G025082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082P05AtanDown ^ 2) 2 3 q11EdgeS002G025082P05AtanH3 q11EdgeS002G025082P05AtanH2 q11EdgeS002G025082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3211c8cdca1f7a71 : q11EdgeS002G025082P05AtanH1 = N3.frac (9552088401457856262271590197509547817085779771088549047695918795980480968402698618241674795997563) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G025082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P05AtanH1_exact : hsum (-q11EdgeS002G025082P05AtanDown ^ 2) 1 5 = q11EdgeS002G025082P05AtanH1 := by
  have hBridge1 : q11EdgeS002G025082P05AtanDown = N3.frac (66961411001) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66961411001 : Int) * (66961411001 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4483830563244843822001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G025082P05AtanDown * q11EdgeS002G025082P05AtanDown) = N3.frac (4483830563244843822001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P05AtanDown ^ 2) = (q11EdgeS002G025082P05AtanDown * q11EdgeS002G025082P05AtanDown) := pow_two q11EdgeS002G025082P05AtanDown
  have hBridge8 : (q11EdgeS002G025082P05AtanDown ^ 2) = N3.frac (4483830563244843822001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P05AtanDown ^ 2)) = N3.frac (-4483830563244843822001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4483830563244843822001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P05AtanH1 = N3.frac (9552088401457856262271590197509547817085779771088549047695918795980480968402698618241674795997563) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3211c8cdca1f7a71
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082P05AtanH2 = N3.frac (18931214519847609731347876098123577258869906939720221252352670707312599317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1582452ef42c1317
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4483830563244843822001 : Int) * (18931214519847609731347876098123577258869906939720221252352670707312599317 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-84884358263437273534074140872611137469391023137755441713585333061174435021675738307236182173317 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082P05AtanDown ^ 2)) * q11EdgeS002G025082P05AtanH2) = N3.frac (-84884358263437273534074140872611137469391023137755441713585333061174435021675738307236182173317) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-84884358263437273534074140872611137469391023137755441713585333061174435021675738307236182173317 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9552088401457856262271590197509547817085779771088549047695918795980480968402698618241674795997563 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G025082P05AtanDown ^ 2)) * q11EdgeS002G025082P05AtanH2)) = N3.frac (9552088401457856262271590197509547817085779771088549047695918795980480968402698618241674795997563) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9552088401457856262271590197509547817085779771088549047695918795980480968402698618241674795997563 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9552088401457856262271590197509547817085779771088549047695918795980480968402698618241674795997563 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G025082P05AtanDown ^ 2)) * q11EdgeS002G025082P05AtanH2)) = q11EdgeS002G025082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082P05AtanDown ^ 2) 1 4 q11EdgeS002G025082P05AtanH2 q11EdgeS002G025082P05AtanH1 q11EdgeS002G025082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_543272ff87c4d340 : q11EdgeS002G025082P05AtanH0 = N3.frac (8694958948195166390617461268686060612025685583528898924316009348668704400328800372714579835466905416177008498828037732597) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G025082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P05AtanH0_exact : hsum (-q11EdgeS002G025082P05AtanDown ^ 2) 0 6 = q11EdgeS002G025082P05AtanH0 := by
  have hBridge1 : q11EdgeS002G025082P05AtanDown = N3.frac (66961411001) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66961411001 : Int) * (66961411001 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4483830563244843822001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G025082P05AtanDown * q11EdgeS002G025082P05AtanDown) = N3.frac (4483830563244843822001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P05AtanDown ^ 2) = (q11EdgeS002G025082P05AtanDown * q11EdgeS002G025082P05AtanDown) := pow_two q11EdgeS002G025082P05AtanDown
  have hBridge8 : (q11EdgeS002G025082P05AtanDown ^ 2) = N3.frac (4483830563244843822001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P05AtanDown ^ 2)) = N3.frac (-4483830563244843822001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4483830563244843822001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P05AtanH0 = N3.frac (8694958948195166390617461268686060612025685583528898924316009348668704400328800372714579835466905416177008498828037732597) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_543272ff87c4d340
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082P05AtanH1 = N3.frac (9552088401457856262271590197509547817085779771088549047695918795980480968402698618241674795997563) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3211c8cdca1f7a71
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4483830563244843822001 : Int) * (9552088401457856262271590197509547817085779771088549047695918795980480968402698618241674795997563 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-42829945917273319497538663921787185388797397089518528768204196656826859718421052472647849216373476328269324302401783563 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082P05AtanDown ^ 2)) * q11EdgeS002G025082P05AtanH1) = N3.frac (-42829945917273319497538663921787185388797397089518528768204196656826859718421052472647849216373476328269324302401783563) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-42829945917273319497538663921787185388797397089518528768204196656826859718421052472647849216373476328269324302401783563 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8694958948195166390617461268686060612025685583528898924316009348668704400328800372714579835466905416177008498828037732597 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G025082P05AtanDown ^ 2)) * q11EdgeS002G025082P05AtanH1)) = N3.frac (8694958948195166390617461268686060612025685583528898924316009348668704400328800372714579835466905416177008498828037732597) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8694958948195166390617461268686060612025685583528898924316009348668704400328800372714579835466905416177008498828037732597 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8694958948195166390617461268686060612025685583528898924316009348668704400328800372714579835466905416177008498828037732597 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G025082P05AtanDown ^ 2)) * q11EdgeS002G025082P05AtanH1)) = q11EdgeS002G025082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082P05AtanDown ^ 2) 0 5 q11EdgeS002G025082P05AtanH1 q11EdgeS002G025082P05AtanH0 q11EdgeS002G025082P05AtanH1_exact hBridge33
theorem q11EdgeS002G025082P05AtanP0_exact : (q11EdgeS002G025082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G025082P05AtanP0 := by
  have hBridge1 : q11EdgeS002G025082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G025082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_73b19149e22192ed : q11EdgeS002G025082P05AtanP1 = N3.frac (4483830563244843822001) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G025082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P05AtanP1_exact : (q11EdgeS002G025082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G025082P05AtanP1 := by
  have hBridge1 : q11EdgeS002G025082P05AtanP1 = N3.frac (4483830563244843822001) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_73b19149e22192ed
  have hBridge2 : q11EdgeS002G025082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G025082P05AtanDown = N3.frac (66961411001) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66961411001 : Int) * (66961411001 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4483830563244843822001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G025082P05AtanDown * q11EdgeS002G025082P05AtanDown) = N3.frac (4483830563244843822001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P05AtanDown ^ 2) = (q11EdgeS002G025082P05AtanDown * q11EdgeS002G025082P05AtanDown) := pow_two q11EdgeS002G025082P05AtanDown
  have hBridge10 : (q11EdgeS002G025082P05AtanDown ^ 2) = N3.frac (4483830563244843822001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4483830563244843822001 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4483830563244843822001 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P05AtanP0 * (q11EdgeS002G025082P05AtanDown ^ 2)) = N3.frac (4483830563244843822001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4483830563244843822001 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (4483830563244843822001 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082P05AtanP0 * (q11EdgeS002G025082P05AtanDown ^ 2)) = q11EdgeS002G025082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P05AtanDown ^ 2) 0 q11EdgeS002G025082P05AtanP0 q11EdgeS002G025082P05AtanP1 q11EdgeS002G025082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8ef589390f3bd2b7 : q11EdgeS002G025082P05AtanP2 = N3.frac (20104736519888573393559579730298057371644001) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G025082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P05AtanP2_exact : (q11EdgeS002G025082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G025082P05AtanP2 := by
  have hBridge1 : q11EdgeS002G025082P05AtanP2 = N3.frac (20104736519888573393559579730298057371644001) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8ef589390f3bd2b7
  have hBridge2 : q11EdgeS002G025082P05AtanP1 = N3.frac (4483830563244843822001) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_73b19149e22192ed
  have hBridge3 : q11EdgeS002G025082P05AtanDown = N3.frac (66961411001) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66961411001 : Int) * (66961411001 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4483830563244843822001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G025082P05AtanDown * q11EdgeS002G025082P05AtanDown) = N3.frac (4483830563244843822001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P05AtanDown ^ 2) = (q11EdgeS002G025082P05AtanDown * q11EdgeS002G025082P05AtanDown) := pow_two q11EdgeS002G025082P05AtanDown
  have hBridge10 : (q11EdgeS002G025082P05AtanDown ^ 2) = N3.frac (4483830563244843822001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4483830563244843822001 : Int) * (4483830563244843822001 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (20104736519888573393559579730298057371644001 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P05AtanP1 * (q11EdgeS002G025082P05AtanDown ^ 2)) = N3.frac (20104736519888573393559579730298057371644001) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20104736519888573393559579730298057371644001 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (20104736519888573393559579730298057371644001 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082P05AtanP1 * (q11EdgeS002G025082P05AtanDown ^ 2)) = q11EdgeS002G025082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P05AtanDown ^ 2) 1 q11EdgeS002G025082P05AtanP1 q11EdgeS002G025082P05AtanP2 q11EdgeS002G025082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ff87a636992958dc : q11EdgeS002G025082P05AtanP3 = N3.frac (90146232073861163266363673016472253001778286385181452685583466001) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G025082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P05AtanP3_exact : (q11EdgeS002G025082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G025082P05AtanP3 := by
  have hBridge1 : q11EdgeS002G025082P05AtanP3 = N3.frac (90146232073861163266363673016472253001778286385181452685583466001) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ff87a636992958dc
  have hBridge2 : q11EdgeS002G025082P05AtanP2 = N3.frac (20104736519888573393559579730298057371644001) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8ef589390f3bd2b7
  have hBridge3 : q11EdgeS002G025082P05AtanDown = N3.frac (66961411001) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66961411001 : Int) * (66961411001 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4483830563244843822001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G025082P05AtanDown * q11EdgeS002G025082P05AtanDown) = N3.frac (4483830563244843822001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P05AtanDown ^ 2) = (q11EdgeS002G025082P05AtanDown * q11EdgeS002G025082P05AtanDown) := pow_two q11EdgeS002G025082P05AtanDown
  have hBridge10 : (q11EdgeS002G025082P05AtanDown ^ 2) = N3.frac (4483830563244843822001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20104736519888573393559579730298057371644001 : Int) * (4483830563244843822001 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (90146232073861163266363673016472253001778286385181452685583466001 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P05AtanP2 * (q11EdgeS002G025082P05AtanDown ^ 2)) = N3.frac (90146232073861163266363673016472253001778286385181452685583466001) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (90146232073861163266363673016472253001778286385181452685583466001 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (90146232073861163266363673016472253001778286385181452685583466001 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082P05AtanP2 * (q11EdgeS002G025082P05AtanDown ^ 2)) = q11EdgeS002G025082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P05AtanDown ^ 2) 2 q11EdgeS002G025082P05AtanP2 q11EdgeS002G025082P05AtanP3 q11EdgeS002G025082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ed40a74f13dfe988 : q11EdgeS002G025082P05AtanP4 = N3.frac (404200430534141305272407646687773037357419672898566228540517743668190790131377479288001) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G025082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P05AtanP4_exact : (q11EdgeS002G025082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G025082P05AtanP4 := by
  have hBridge1 : q11EdgeS002G025082P05AtanP4 = N3.frac (404200430534141305272407646687773037357419672898566228540517743668190790131377479288001) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ed40a74f13dfe988
  have hBridge2 : q11EdgeS002G025082P05AtanP3 = N3.frac (90146232073861163266363673016472253001778286385181452685583466001) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ff87a636992958dc
  have hBridge3 : q11EdgeS002G025082P05AtanDown = N3.frac (66961411001) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66961411001 : Int) * (66961411001 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4483830563244843822001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G025082P05AtanDown * q11EdgeS002G025082P05AtanDown) = N3.frac (4483830563244843822001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P05AtanDown ^ 2) = (q11EdgeS002G025082P05AtanDown * q11EdgeS002G025082P05AtanDown) := pow_two q11EdgeS002G025082P05AtanDown
  have hBridge10 : (q11EdgeS002G025082P05AtanDown ^ 2) = N3.frac (4483830563244843822001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (90146232073861163266363673016472253001778286385181452685583466001 : Int) * (4483830563244843822001 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (404200430534141305272407646687773037357419672898566228540517743668190790131377479288001 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P05AtanP3 * (q11EdgeS002G025082P05AtanDown ^ 2)) = N3.frac (404200430534141305272407646687773037357419672898566228540517743668190790131377479288001) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (404200430534141305272407646687773037357419672898566228540517743668190790131377479288001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (404200430534141305272407646687773037357419672898566228540517743668190790131377479288001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082P05AtanP3 * (q11EdgeS002G025082P05AtanDown ^ 2)) = q11EdgeS002G025082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P05AtanDown ^ 2) 3 q11EdgeS002G025082P05AtanP3 q11EdgeS002G025082P05AtanP4 q11EdgeS002G025082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_fb0a44efc4f937ff : q11EdgeS002G025082P05AtanP5 = N3.frac (1812366244105707177807563305915041643972871482941881240217448536292118008153265777546072897918294381059110001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G025082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P05AtanP5_exact : (q11EdgeS002G025082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G025082P05AtanP5 := by
  have hBridge1 : q11EdgeS002G025082P05AtanP5 = N3.frac (1812366244105707177807563305915041643972871482941881240217448536292118008153265777546072897918294381059110001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fb0a44efc4f937ff
  have hBridge2 : q11EdgeS002G025082P05AtanP4 = N3.frac (404200430534141305272407646687773037357419672898566228540517743668190790131377479288001) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ed40a74f13dfe988
  have hBridge3 : q11EdgeS002G025082P05AtanDown = N3.frac (66961411001) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66961411001 : Int) * (66961411001 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4483830563244843822001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G025082P05AtanDown * q11EdgeS002G025082P05AtanDown) = N3.frac (4483830563244843822001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P05AtanDown ^ 2) = (q11EdgeS002G025082P05AtanDown * q11EdgeS002G025082P05AtanDown) := pow_two q11EdgeS002G025082P05AtanDown
  have hBridge10 : (q11EdgeS002G025082P05AtanDown ^ 2) = N3.frac (4483830563244843822001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (404200430534141305272407646687773037357419672898566228540517743668190790131377479288001 : Int) * (4483830563244843822001 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1812366244105707177807563305915041643972871482941881240217448536292118008153265777546072897918294381059110001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P05AtanP4 * (q11EdgeS002G025082P05AtanDown ^ 2)) = N3.frac (1812366244105707177807563305915041643972871482941881240217448536292118008153265777546072897918294381059110001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1812366244105707177807563305915041643972871482941881240217448536292118008153265777546072897918294381059110001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1812366244105707177807563305915041643972871482941881240217448536292118008153265777546072897918294381059110001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082P05AtanP4 * (q11EdgeS002G025082P05AtanDown ^ 2)) = q11EdgeS002G025082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P05AtanDown ^ 2) 4 q11EdgeS002G025082P05AtanP4 q11EdgeS002G025082P05AtanP5 q11EdgeS002G025082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f150346472f287b1 : q11EdgeS002G025082P05AtanP6 = N3.frac (8126343157114435124654466367290525492168327464791336417445611391114095512914581611750605673076362957818482844940315757944322932001) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G025082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P05AtanP6_exact : (q11EdgeS002G025082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G025082P05AtanP6 := by
  have hBridge1 : q11EdgeS002G025082P05AtanP6 = N3.frac (8126343157114435124654466367290525492168327464791336417445611391114095512914581611750605673076362957818482844940315757944322932001) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f150346472f287b1
  have hBridge2 : q11EdgeS002G025082P05AtanP5 = N3.frac (1812366244105707177807563305915041643972871482941881240217448536292118008153265777546072897918294381059110001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fb0a44efc4f937ff
  have hBridge3 : q11EdgeS002G025082P05AtanDown = N3.frac (66961411001) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66961411001 : Int) * (66961411001 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4483830563244843822001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G025082P05AtanDown * q11EdgeS002G025082P05AtanDown) = N3.frac (4483830563244843822001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P05AtanDown ^ 2) = (q11EdgeS002G025082P05AtanDown * q11EdgeS002G025082P05AtanDown) := pow_two q11EdgeS002G025082P05AtanDown
  have hBridge10 : (q11EdgeS002G025082P05AtanDown ^ 2) = N3.frac (4483830563244843822001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1812366244105707177807563305915041643972871482941881240217448536292118008153265777546072897918294381059110001 : Int) * (4483830563244843822001 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (8126343157114435124654466367290525492168327464791336417445611391114095512914581611750605673076362957818482844940315757944322932001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P05AtanP5 * (q11EdgeS002G025082P05AtanDown ^ 2)) = N3.frac (8126343157114435124654466367290525492168327464791336417445611391114095512914581611750605673076362957818482844940315757944322932001) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8126343157114435124654466367290525492168327464791336417445611391114095512914581611750605673076362957818482844940315757944322932001 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (8126343157114435124654466367290525492168327464791336417445611391114095512914581611750605673076362957818482844940315757944322932001 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082P05AtanP5 * (q11EdgeS002G025082P05AtanDown ^ 2)) = q11EdgeS002G025082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P05AtanDown ^ 2) 5 q11EdgeS002G025082P05AtanP5 q11EdgeS002G025082P05AtanP6 q11EdgeS002G025082P05AtanP5_exact hBridge19
def q11EdgeS002G025082P05AtanSeries : QI := ⟨((2287573971784333916981281404275793946564567979679730089471428327146576968383603114305290309832899603555616233793943860308856177939010389488349864969851287519 : Rat) / (45045 * 2 ^ 507)), ((2287573971805270311437252859102266508812120077554775653726516253927029011202377770540524847769469611830743728500859817209364518918936709374064556415564466209 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G025082P05AtanShifted : QI := ⟨((2287573971784333916981281404275793946564567979679730089471428327146576968383603114305290309832899603555616233793943860308856177939010389488349864969851287519 : Rat) / (45045 * 2 ^ 507)), ((2287573971805270311437252859102266508812120077554775653726516253927029011202377770540524847769469611830743728500859817209364518918936709374064556415564466209 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G025082P05AtanPositive : QI := ⟨((521831196606143298319399776164349432297850683675348097617527868732717913554268652816743674569823955499118854690101473686899735963240058379116597589818242307561124749319971 : Rat) / (859165191650390625 * 2 ^ 507)), ((521831196606542628354615905047394416295000882440281665707862018226839815047757547592664625648741670382597902685565054441488431928421464851529187881627766834333734411493597 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS002G025082P05AtanValue : QI := ⟨((1593842452539 : Rat) / 1099511627776), ((1593842452541 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7cec346c70b7e9c1 : q11EdgeS002G025082P05AtanSeries.lo = N3.frac (2287573971784333916981281404275793946564567979679730089471428327146576968383603114305290309832899603555616233793943860308856177939010389488349864969851287519) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G025082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_269bb5b5feb975d9 : q11EdgeS002G025082P05AtanSeries.hi = N3.frac (2287573971805270311437252859102266508812120077554775653726516253927029011202377770540524847769469611830743728500859817209364518918936709374064556415564466209) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G025082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P05AtanSeries_exact : atser q11EdgeS002G025082P05AtanRatio = q11EdgeS002G025082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G025082P05AtanRatio q11EdgeS002G025082P05AtanDown q11EdgeS002G025082P05AtanUp q11EdgeS002G025082P05AtanH0 q11EdgeS002G025082P05AtanP6 q11EdgeS002G025082P05AtanSeries
    q11EdgeS002G025082P05AtanDown_exact q11EdgeS002G025082P05AtanUp_exact q11EdgeS002G025082P05AtanH0_exact q11EdgeS002G025082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082P05AtanDown = N3.frac (66961411001) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G025082P05AtanUp = N3.frac (133922822003) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G025082P05AtanH0 = N3.frac (8694958948195166390617461268686060612025685583528898924316009348668704400328800372714579835466905416177008498828037732597) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_543272ff87c4d340
  have hBridge7 : q11EdgeS002G025082P05AtanP6 = N3.frac (8126343157114435124654466367290525492168327464791336417445611391114095512914581611750605673076362957818482844940315757944322932001) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f150346472f287b1
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (66961411001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66961411001 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G025082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (66961411001 : Int) * (8694958948195166390617461268686060612025685583528898924316009348668704400328800372714579835466905416177008498828037732597 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (582226719766919203843717534179686195881449535527479116832111094800363427536594041294622966427726410306221620256694261434763852099597 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G025082P05AtanDown * q11EdgeS002G025082P05AtanH0) = N3.frac (582226719766919203843717534179686195881449535527479116832111094800363427536594041294622966427726410306221620256694261434763852099597) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (66961411001 : Int) * (8126343157114435124654466367290525492168327464791336417445611391114095512914581611750605673076362957818482844940315757944322932001 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (544151404078703607571938390530472300254351182044649034552634490924118308924643202710389317585548580076735456134316236782426638724388336343001 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G025082P05AtanDown * q11EdgeS002G025082P05AtanP6) = N3.frac (544151404078703607571938390530472300254351182044649034552634490924118308924643202710389317585548580076735456134316236782426638724388336343001) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (544151404078703607571938390530472300254351182044649034552634490924118308924643202710389317585548580076735456134316236782426638724388336343001 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (544151404078703607571938390530472300254351182044649034552634490924118308924643202710389317585548580076735456134316236782426638724388336343001 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G025082P05AtanDown * q11EdgeS002G025082P05AtanP6) / (13 : Rat)) = N3.frac (544151404078703607571938390530472300254351182044649034552634490924118308924643202710389317585548580076735456134316236782426638724388336343001) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((582226719766919203843717534179686195881449535527479116832111094800363427536594041294622966427726410306221620256694261434763852099597 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (544151404078703607571938390530472300254351182044649034552634490924118308924643202710389317585548580076735456134316236782426638724388336343001 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2287573971784333916981281404275793946564567979679730089471428327146576968383603114305290309832899603555616233793943860308856177939010389488349864969851287519 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G025082P05AtanDown * q11EdgeS002G025082P05AtanH0) - ((q11EdgeS002G025082P05AtanDown * q11EdgeS002G025082P05AtanP6) / (13 : Rat))) = N3.frac (2287573971784333916981281404275793946564567979679730089471428327146576968383603114305290309832899603555616233793943860308856177939010389488349864969851287519) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((582226719766919203843717534179686195881449535527479116832111094800363427536594041294622966427726410306221620256694261434763852099597 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (544151404078703607571938390530472300254351182044649034552634490924118308924643202710389317585548580076735456134316236782426638724388336343001 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2287573971788104886211546820276267479610944152720492743162997744956026725405707254186138087227682601526484085453875637019866989459912606094709876140708284449 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G025082P05AtanDown * q11EdgeS002G025082P05AtanH0) + ((q11EdgeS002G025082P05AtanDown * q11EdgeS002G025082P05AtanP6) / (13 : Rat))) = N3.frac (2287573971788104886211546820276267479610944152720492743162997744956026725405707254186138087227682601526484085453875637019866989459912606094709876140708284449) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((133922822003 : Int) * 549755813888 - (66961411001 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G025082P05AtanUp - q11EdgeS002G025082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2287573971788104886211546820276267479610944152720492743162997744956026725405707254186138087227682601526484085453875637019866989459912606094709876140708284449 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2287573971805270311437252859102266508812120077554775653726516253927029011202377770540524847769469611830743728500859817209364518918936709374064556415564466209 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G025082P05AtanDown * q11EdgeS002G025082P05AtanH0) + ((q11EdgeS002G025082P05AtanDown * q11EdgeS002G025082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G025082P05AtanUp - q11EdgeS002G025082P05AtanDown)) = N3.frac (2287573971805270311437252859102266508812120077554775653726516253927029011202377770540524847769469611830743728500859817209364518918936709374064556415564466209) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G025082P05AtanSeries.lo = N3.frac (2287573971784333916981281404275793946564567979679730089471428327146576968383603114305290309832899603555616233793943860308856177939010389488349864969851287519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7cec346c70b7e9c1
  have hBridge52 : q11EdgeS002G025082P05AtanSeries.hi = N3.frac (2287573971805270311437252859102266508812120077554775653726516253927029011202377770540524847769469611830743728500859817209364518918936709374064556415564466209) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_269bb5b5feb975d9
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2287573971784333916981281404275793946564567979679730089471428327146576968383603114305290309832899603555616233793943860308856177939010389488349864969851287519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2287573971784333916981281404275793946564567979679730089471428327146576968383603114305290309832899603555616233793943860308856177939010389488349864969851287519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G025082P05AtanDown * q11EdgeS002G025082P05AtanH0) - ((q11EdgeS002G025082P05AtanDown * q11EdgeS002G025082P05AtanP6) / (13 : Rat))) = q11EdgeS002G025082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2287573971805270311437252859102266508812120077554775653726516253927029011202377770540524847769469611830743728500859817209364518918936709374064556415564466209 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2287573971805270311437252859102266508812120077554775653726516253927029011202377770540524847769469611830743728500859817209364518918936709374064556415564466209 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G025082P05AtanDown * q11EdgeS002G025082P05AtanH0) + ((q11EdgeS002G025082P05AtanDown * q11EdgeS002G025082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G025082P05AtanUp - q11EdgeS002G025082P05AtanDown)) = q11EdgeS002G025082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a156b16ca4974a3d : q11EdgeS002G025082P05AtanShifted.lo = N3.frac (2287573971784333916981281404275793946564567979679730089471428327146576968383603114305290309832899603555616233793943860308856177939010389488349864969851287519) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G025082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8c9532858e815cc6 : q11EdgeS002G025082P05AtanShifted.hi = N3.frac (2287573971805270311437252859102266508812120077554775653726516253927029011202377770540524847769469611830743728500859817209364518918936709374064556415564466209) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G025082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P05AtanShifted_exact : atanS q11EdgeS002G025082P05AtanReduced = q11EdgeS002G025082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G025082P05AtanReduced q11EdgeS002G025082P05AtanRatio q11EdgeS002G025082P05AtanIndex q11EdgeS002G025082P05AtanSeries q11EdgeS002G025082P05AtanShifted
    q11EdgeS002G025082P05AtanIndex_exact q11EdgeS002G025082P05AtanRatio_exact q11EdgeS002G025082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082P05AtanSeries.lo = N3.frac (2287573971784333916981281404275793946564567979679730089471428327146576968383603114305290309832899603555616233793943860308856177939010389488349864969851287519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7cec346c70b7e9c1
  have hBridge5 : q11EdgeS002G025082P05AtanSeries.hi = N3.frac (2287573971805270311437252859102266508812120077554775653726516253927029011202377770540524847769469611830743728500859817209364518918936709374064556415564466209) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_269bb5b5feb975d9
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (2287573971784333916981281404275793946564567979679730089471428327146576968383603114305290309832899603555616233793943860308856177939010389488349864969851287519 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2287573971784333916981281404275793946564567979679730089471428327146576968383603114305290309832899603555616233793943860308856177939010389488349864969851287519 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G025082P05AtanSeries.lo) = N3.frac (2287573971784333916981281404275793946564567979679730089471428327146576968383603114305290309832899603555616233793943860308856177939010389488349864969851287519) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (2287573971805270311437252859102266508812120077554775653726516253927029011202377770540524847769469611830743728500859817209364518918936709374064556415564466209 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2287573971805270311437252859102266508812120077554775653726516253927029011202377770540524847769469611830743728500859817209364518918936709374064556415564466209 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G025082P05AtanSeries.hi) = N3.frac (2287573971805270311437252859102266508812120077554775653726516253927029011202377770540524847769469611830743728500859817209364518918936709374064556415564466209) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G025082P05AtanShifted.lo = N3.frac (2287573971784333916981281404275793946564567979679730089471428327146576968383603114305290309832899603555616233793943860308856177939010389488349864969851287519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a156b16ca4974a3d
  have hBridge17 : q11EdgeS002G025082P05AtanShifted.hi = N3.frac (2287573971805270311437252859102266508812120077554775653726516253927029011202377770540524847769469611830743728500859817209364518918936709374064556415564466209) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8c9532858e815cc6
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2287573971784333916981281404275793946564567979679730089471428327146576968383603114305290309832899603555616233793943860308856177939010389488349864969851287519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2287573971784333916981281404275793946564567979679730089471428327146576968383603114305290309832899603555616233793943860308856177939010389488349864969851287519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G025082P05AtanSeries.lo) = q11EdgeS002G025082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2287573971805270311437252859102266508812120077554775653726516253927029011202377770540524847769469611830743728500859817209364518918936709374064556415564466209 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2287573971805270311437252859102266508812120077554775653726516253927029011202377770540524847769469611830743728500859817209364518918936709374064556415564466209 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G025082P05AtanSeries.hi) = q11EdgeS002G025082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G025082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_298a922b4f692278 : q11EdgeS002G025082P05AtanPositive.lo = N3.frac (521831196606143298319399776164349432297850683675348097617527868732717913554268652816743674569823955499118854690101473686899735963240058379116597589818242307561124749319971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G025082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_894e8be404e68d58 : q11EdgeS002G025082P05AtanPositive.hi = N3.frac (521831196606542628354615905047394416295000882440281665707862018226839815047757547592664625648741670382597902685565054441488431928421464851529187881627766834333734411493597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G025082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P05AtanPositive_exact : atanP q11EdgeS002G025082P05AtanMagnitude = q11EdgeS002G025082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G025082P05AtanMagnitude q11EdgeS002G025082P05AtanReduced q11EdgeS002G025082P05AtanShifted q11EdgeS002G025082P05AtanPositive
    q11EdgeS002G025082P05AtanReduced_exact q11EdgeS002G025082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082P05AtanMagnitude = N3.frac (3811644873450407723813) (464266338825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (464266338825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 464266338824999999999 rfl
  have hInt7 : (1 : Int) * 464266338825000000000 < (3811644873450407723813 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3347378534625407723812 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G025082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G025082P05AtanShifted.lo = N3.frac (2287573971784333916981281404275793946564567979679730089471428327146576968383603114305290309832899603555616233793943860308856177939010389488349864969851287519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a156b16ca4974a3d
  have hBridge24 : q11EdgeS002G025082P05AtanShifted.hi = N3.frac (2287573971805270311437252859102266508812120077554775653726516253927029011202377770540524847769469611830743728500859817209364518918936709374064556415564466209) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8c9532858e815cc6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (2287573971805270311437252859102266508812120077554775653726516253927029011202377770540524847769469611830743728500859817209364518918936709374064556415564466209 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (521831196606143298319399776164349432297850683675348097617527868732717913554268652816743674569823955499118854690101473686899735963240058379116597589818242307561124749319971 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G025082P05AtanShifted.hi) = N3.frac (521831196606143298319399776164349432297850683675348097617527868732717913554268652816743674569823955499118854690101473686899735963240058379116597589818242307561124749319971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (2287573971784333916981281404275793946564567979679730089471428327146576968383603114305290309832899603555616233793943860308856177939010389488349864969851287519 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (521831196606542628354615905047394416295000882440281665707862018226839815047757547592664625648741670382597902685565054441488431928421464851529187881627766834333734411493597 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G025082P05AtanShifted.lo) = N3.frac (521831196606542628354615905047394416295000882440281665707862018226839815047757547592664625648741670382597902685565054441488431928421464851529187881627766834333734411493597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G025082P05AtanPositive.lo = N3.frac (521831196606143298319399776164349432297850683675348097617527868732717913554268652816743674569823955499118854690101473686899735963240058379116597589818242307561124749319971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_298a922b4f692278
  have hBridge46 : q11EdgeS002G025082P05AtanPositive.hi = N3.frac (521831196606542628354615905047394416295000882440281665707862018226839815047757547592664625648741670382597902685565054441488431928421464851529187881627766834333734411493597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_894e8be404e68d58
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (521831196606143298319399776164349432297850683675348097617527868732717913554268652816743674569823955499118854690101473686899735963240058379116597589818242307561124749319971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (521831196606143298319399776164349432297850683675348097617527868732717913554268652816743674569823955499118854690101473686899735963240058379116597589818242307561124749319971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G025082P05AtanShifted.hi) = q11EdgeS002G025082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (521831196606542628354615905047394416295000882440281665707862018226839815047757547592664625648741670382597902685565054441488431928421464851529187881627766834333734411493597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (521831196606542628354615905047394416295000882440281665707862018226839815047757547592664625648741670382597902685565054441488431928421464851529187881627766834333734411493597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G025082P05AtanShifted.lo) = q11EdgeS002G025082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G025082P05AtanValue_exact : atanI q11EdgeS002G025082P05AtanArgument = q11EdgeS002G025082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G025082P05AtanArgument q11EdgeS002G025082P05AtanMagnitude q11EdgeS002G025082P05AtanPositive q11EdgeS002G025082P05AtanValue
    q11EdgeS002G025082P05AtanMagnitude_exact q11EdgeS002G025082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082P05AtanArgument = N3.frac (3811644873450407723813) (464266338825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (464266338825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 464266338824999999999 rfl
  have hInt7 : (0 : Int) * 464266338825000000000 ≤ (3811644873450407723813 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3811644873450407723813 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G025082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G025082P05AtanPositive.lo = N3.frac (521831196606143298319399776164349432297850683675348097617527868732717913554268652816743674569823955499118854690101473686899735963240058379116597589818242307561124749319971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_298a922b4f692278
  have hBridge10 : q11EdgeS002G025082P05AtanPositive.hi = N3.frac (521831196606542628354615905047394416295000882440281665707862018226839815047757547592664625648741670382597902685565054441488431928421464851529187881627766834333734411493597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_894e8be404e68d58
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1593842452539 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (521831196606143298319399776164349432297850683675348097617527868732717913554268652816743674569823955499118854690101473686899735963240058379116597589818242307561124749319971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 210453578595130529129524476144519308264015625602228752452517717433105022197324697781815223018859748672972166704140398627370947775979477606180819402189905742201263275114496 rfl
  have hInt13 : (521831196606143298319399776164349432297850683675348097617527868732717913554268652816743674569823955499118854690101473686899735963240058379116597589818242307561124749319971 : Int) * 1099511627776 < ((1593842452539 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 149531479834268178230690684728525622916645118938810928803036139197486644939024338655481899317127440679717507823510830373142214629072786871571093501285294257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS002G025082P05AtanPositive.lo) = N3.frac (1593842452539) 1099511627776 := root129_rdn_cert (1593842452539 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1593842452541 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (521831196606542628354615905047394416295000882440281665707862018226839815047757547592664625648741670382597902685565054441488431928421464851529187881627766834333734411493597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 289536537206065093935508397409960366277407120568221593239462715680813515513003351627398228579182790803274031379932651672629434982396402752494059471062847210190240871350271 rfl
  have hInt17 : (521831196606542628354615905047394416295000882440281665707862018226839815047757547592664625648741670382597902685565054441488431928421464851529187881627766834333734411493597 : Int) * 1099511627776 ≤ (1593842452541 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 70448521223333613424706763463084564903253623972818088016091140949778151623345684809898893756804398549415643147718577327883727422655861725257853432412352789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS002G025082P05AtanPositive.hi) = N3.frac (1593842452541) 1099511627776 := root129_rup_cert (1593842452541 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G025082P05AtanValue.lo = N3.frac (1593842452539) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G025082P05AtanValue.hi = N3.frac (1593842452541) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1593842452539 : Int) * 1099511627776 = (1593842452539 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G025082P05AtanPositive.lo) = q11EdgeS002G025082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1593842452541 : Int) * 1099511627776 = (1593842452541 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G025082P05AtanPositive.hi) = q11EdgeS002G025082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G025082P05 : EV := ⟨⟨((-333799871203 : Rat) / 549755813888), ((-667599742403 : Rat) / 1099511627776)⟩, ⟨((464630173107 : Rat) / 1099511627776), ((116157543277 : Rat) / 274877906944)⟩, ⟨((1593842452539 : Rat) / 1099511627776), ((1593842452541 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G025082P05AtU_exact : edge q11EdgeS002G025082P05U q11EdgeS002G025082Y = q11EdgeS002G025082P05 := by
  refine q11Edge082_exact q11EdgeS002G025082P05U q11EdgeS002G025082Y q11EdgeS002G025082P05LogArgument q11EdgeS002G025082P05AtanArgument q11EdgeS002G025082P05LogValue q11EdgeS002G025082P05AtanValue q11EdgeS002G025082P05
    q11EdgeS002G025082P05LogArgument_exact q11EdgeS002G025082P05AtanArgument_exact q11EdgeS002G025082P05LogValue_exact q11EdgeS002G025082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082P05U = N3.frac (3811644873450407723813) (2516440817937565622500) := rfl
  have hBridge5 : q11EdgeS002G025082Y = N3.frac (810945570000000) (4395529812991381) := rfl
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
  have hInt17 : 0 < (2516440817937565622500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2516440817937565622499 rfl
  have hInt18 : (0 : Int) * 2516440817937565622500 ≤ (3811644873450407723813 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3811644873450407723813 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G025082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (4395529812991381 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4395529812991380 rfl
  have hInt22 : (0 : Int) * 4395529812991381 ≤ (810945570000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 810945570000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G025082P05LogValue.lo = N3.frac (464630173107) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G025082P05LogValue.hi = N3.frac (116157543277) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (464630173107 : Int) * (1099511627776 : Int) = (464630173107 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P05LogValue.lo) = N3.frac (464630173107) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (116157543277 : Int) * (274877906944 : Int) = (116157543277 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P05LogValue.hi) = N3.frac (116157543277) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G025082P05AtanValue.lo = N3.frac (1593842452539) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G025082P05AtanValue.hi = N3.frac (1593842452541) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((464630173107 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-634881454669 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P05LogValue.lo) - (1 : Rat)) = N3.frac (-634881454669) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2516440817937565622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2766855939932501636733793730560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3811644873450407723813 : Int) * (-634881454669 : Int) * (2766855939932501636733793730560000 : Int) = (-2419942641937831272925550631332897 : Int) * 2516440817937565622500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G025082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P05LogValue.lo) - (1 : Rat))) = N3.frac (-2419942641937831272925550631332897) (2766855939932501636733793730560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (37757313590781954649751552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (810945570000000 : Int) * (1593842452539 : Int) * (37757313590781954649751552 : Int) = (10097808407534666423671875 : Int) * 4395529812991381 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G025082Y * q11EdgeS002G025082P05AtanValue.lo) = N3.frac (10097808407534666423671875) (37757313590781954649751552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2766855939932501636733793730560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (37757313590781954649751552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2766855939932501636733793730560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2419942641937831272925550631332897 : Int) * 37757313590781954649751552 + (10097808407534666423671875 : Int) * 2766855939932501636733793730560000) * (2766855939932501636733793730560000 : Int) = (-1679975241833690917398875631332897 : Int) * 2766855939932501636733793730560000 * 37757313590781954649751552 := rfl
  have hBridge57 : ((q11EdgeS002G025082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082P05AtanValue.lo)) = N3.frac (-1679975241833690917398875631332897) (2766855939932501636733793730560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((116157543277 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-158720363667 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P05LogValue.hi) - (1 : Rat)) = N3.frac (-158720363667) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2516440817937565622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (691713984983125409183448432640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3811644873450407723813 : Int) * (-158720363667 : Int) * (691713984983125409183448432640000 : Int) = (-604985660483504907013025055902271 : Int) * 2516440817937565622500 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS002G025082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P05LogValue.hi) - (1 : Rat))) = N3.frac (-604985660483504907013025055902271) (691713984983125409183448432640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (37757313590781954649751552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (810945570000000 : Int) * (1593842452541 : Int) * (37757313590781954649751552 : Int) = (10097808407547337448203125 : Int) * 4395529812991381 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G025082Y * q11EdgeS002G025082P05AtanValue.hi) = N3.frac (10097808407547337448203125) (37757313590781954649751552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (691713984983125409183448432640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (37757313590781954649751552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (691713984983125409183448432640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-604985660483504907013025055902271 : Int) * 37757313590781954649751552 + (10097808407547337448203125 : Int) * 691713984983125409183448432640000) * (691713984983125409183448432640000 : Int) = (-419993810457237684961943805902271 : Int) * 691713984983125409183448432640000 * 37757313590781954649751552 := rfl
  have hBridge77 : ((q11EdgeS002G025082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082P05AtanValue.hi)) = N3.frac (-419993810457237684961943805902271) (691713984983125409183448432640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2766855939932501636733793730560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-667599742406 : Int) * 2766855939932501636733793730560000 ≤ (-1679975241833690917398875631332897 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1508350043349576437980521119612928 rfl
  have hInt80 : (-1679975241833690917398875631332897 : Int) * 1099511627776 < ((-667599742406 : Int)+1) * 2766855939932501636733793730560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1258505896582925198753272610947071 rfl
  have hBridge81 : (rdn ((q11EdgeS002G025082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082P05AtanValue.lo))) = N3.frac (-667599742406) 1099511627776 := root129_rdn_cert (-667599742406 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (691713984983125409183448432640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-667599742403 : Int)-1) * 691713984983125409183448432640000 < (-419993810457237684961943805902271 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 296629624660558970234962081480703 rfl
  have hInt84 : (-419993810457237684961943805902271 : Int) * 1099511627776 ≤ (-667599742403 : Int) * 691713984983125409183448432640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 395084360322566438948486351159296 rfl
  have hBridge85 : (rup ((q11EdgeS002G025082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082P05AtanValue.hi))) = N3.frac (-667599742403) 1099511627776 := root129_rup_cert (-667599742403 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G025082P05.g.lo = N3.frac (-333799871203) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-667599742406 : Int) * 549755813888 = (-333799871203 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G025082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082P05AtanValue.lo))) = q11EdgeS002G025082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G025082P05.g.hi = N3.frac (-667599742403) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-667599742403 : Int) * 1099511627776 = (-667599742403 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G025082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082P05AtanValue.hi))) = q11EdgeS002G025082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G025082P05.l.lo = N3.frac (464630173107) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (464630173107 : Int) * 1099511627776 = (464630173107 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P05LogValue.lo) = q11EdgeS002G025082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G025082P05.l.hi = N3.frac (116157543277) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (116157543277 : Int) * 274877906944 = (116157543277 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P05LogValue.hi) = q11EdgeS002G025082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G025082P05.a.lo = N3.frac (1593842452539) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1593842452539 : Int) * 1099511627776 = (1593842452539 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G025082P05AtanValue.lo = q11EdgeS002G025082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G025082P05.a.hi = N3.frac (1593842452541) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1593842452541 : Int) * 1099511627776 = (1593842452541 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G025082P05AtanValue.hi = q11EdgeS002G025082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G025082P05_exact : edge (q11EdgeS002G025082X - pinnedEdge 5) q11EdgeS002G025082Y = q11EdgeS002G025082P05 := by
  rw [q11EdgeS002G025082P05U_exact]
  exact q11EdgeS002G025082P05AtU_exact

end Li2Lean.P0.Q11Data
end
