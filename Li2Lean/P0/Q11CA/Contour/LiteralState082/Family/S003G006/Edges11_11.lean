/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G006.Coordinates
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
def q11EdgeS003G006082F02U : Rat := ((24643299537582547019429 : Rat) / 5047365536463761605000)
def q11EdgeS003G006082F02LogArgument : Rat := ((608534160147864236921592672438591611703486041 : Rat) / 25475898858682115980209165386272176025000000)
def q11EdgeS003G006082F02AtanArgument : Rat := ((24643299537582547019429 : Rat) / 1114427229050000000000)
theorem q11EdgeS003G006082F02U_exact : q11EdgeS003G006082X + frequencyEdge 2 = q11EdgeS003G006082F02U := by
  have hBridge1 : q11EdgeS003G006082X = N3.frac (12024885696423143006929) (5047365536463761605000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12024885696423143006929 : Int) * 2 + (5 : Int) * 5047365536463761605000) * (5047365536463761605000 : Int) = (24643299537582547019429 : Int) * 5047365536463761605000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G006082X + frequencyEdge 2) = N3.frac (24643299537582547019429) (5047365536463761605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G006082F02U = N3.frac (24643299537582547019429) (5047365536463761605000) := rfl
  have hInt9 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24643299537582547019429 : Int) * 5047365536463761605000 = (24643299537582547019429 : Int) * 5047365536463761605000 := rfl
  have hBridge12 : (q11EdgeS003G006082X + frequencyEdge 2) = q11EdgeS003G006082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G006082F02LogArgument_exact : q11EdgeS003G006082F02U ^ 2 + q11EdgeS003G006082Y ^ 2 = q11EdgeS003G006082F02LogArgument := by
  have hBridge1 : q11EdgeS003G006082F02U = N3.frac (24643299537582547019429) (5047365536463761605000) := rfl
  have hInt2 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24643299537582547019429 : Int) * (24643299537582547019429 : Int) * (25475898858682115980209165386272176025000000 : Int) = (607292212099016175757690172438591611703486041 : Int) * 5047365536463761605000 * 5047365536463761605000 := rfl
  have hBridge6 : (q11EdgeS003G006082F02U * q11EdgeS003G006082F02U) = N3.frac (607292212099016175757690172438591611703486041) (25475898858682115980209165386272176025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F02U ^ 2) = (q11EdgeS003G006082F02U * q11EdgeS003G006082F02U) := pow_two q11EdgeS003G006082F02U
  have hBridge8 : (q11EdgeS003G006082F02U ^ 2) = N3.frac (607292212099016175757690172438591611703486041) (25475898858682115980209165386272176025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082Y = N3.frac (222885445810000000) (1009473107292752321) := rfl
  have hInt10 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1019035954347284639208366615450887041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (222885445810000000 : Int) * (222885445810000000 : Int) * (1019035954347284639208366615450887041 : Int) = (49677921953922446556100000000000000 : Int) * 1009473107292752321 * 1009473107292752321 := rfl
  have hBridge14 : (q11EdgeS003G006082Y * q11EdgeS003G006082Y) = N3.frac (49677921953922446556100000000000000) (1019035954347284639208366615450887041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G006082Y ^ 2) = (q11EdgeS003G006082Y * q11EdgeS003G006082Y) := pow_two q11EdgeS003G006082Y
  have hBridge16 : (q11EdgeS003G006082Y ^ 2) = N3.frac (49677921953922446556100000000000000) (1019035954347284639208366615450887041) := hBridge15.trans hBridge14
  have hInt17 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1019035954347284639208366615450887041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((607292212099016175757690172438591611703486041 : Int) * 1019035954347284639208366615450887041 + (49677921953922446556100000000000000 : Int) * 25475898858682115980209165386272176025000000) * (25475898858682115980209165386272176025000000 : Int) = (608534160147864236921592672438591611703486041 : Int) * 25475898858682115980209165386272176025000000 * 1019035954347284639208366615450887041 := rfl
  have hBridge21 : ((q11EdgeS003G006082F02U ^ 2) + (q11EdgeS003G006082Y ^ 2)) = N3.frac (608534160147864236921592672438591611703486041) (25475898858682115980209165386272176025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G006082F02LogArgument = N3.frac (608534160147864236921592672438591611703486041) (25475898858682115980209165386272176025000000) := rfl
  have hInt23 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (608534160147864236921592672438591611703486041 : Int) * 25475898858682115980209165386272176025000000 = (608534160147864236921592672438591611703486041 : Int) * 25475898858682115980209165386272176025000000 := rfl
  have hBridge26 : ((q11EdgeS003G006082F02U ^ 2) + (q11EdgeS003G006082Y ^ 2)) = q11EdgeS003G006082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G006082F02AtanArgument_exact : q11EdgeS003G006082F02U / q11EdgeS003G006082Y = q11EdgeS003G006082F02AtanArgument := by
  have hBridge1 : q11EdgeS003G006082F02U = N3.frac (24643299537582547019429) (5047365536463761605000) := rfl
  have hBridge2 : q11EdgeS003G006082Y = N3.frac (222885445810000000) (1009473107292752321) := rfl
  have hInt3 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (222885445810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24643299537582547019429 : Int) * 1009473107292752321 * (1114427229050000000000 : Int) = (24643299537582547019429 : Int) * 5047365536463761605000 * (222885445810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G006082F02U / q11EdgeS003G006082Y) = N3.frac (24643299537582547019429) (1114427229050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G006082F02AtanArgument = N3.frac (24643299537582547019429) (1114427229050000000000) := rfl
  have hInt10 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24643299537582547019429 : Int) * 1114427229050000000000 = (24643299537582547019429 : Int) * 1114427229050000000000 := rfl
  have hBridge13 : (q11EdgeS003G006082F02U / q11EdgeS003G006082Y) = q11EdgeS003G006082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G006082F02LogK : Int := 5
def q11EdgeS003G006082F02LogDown : Rat := ((410369711519 : Rat) / 549755813888)
def q11EdgeS003G006082F02LogUp : Rat := ((820739423039 : Rat) / 1099511627776)
def q11EdgeS003G006082F02LogY : Rat := ((-139386102369 : Rat) / 960125525407)
theorem q11EdgeS003G006082F02LogK_exact : logRed q11EdgeS003G006082F02LogArgument = q11EdgeS003G006082F02LogK := by
  have hBridge1 : q11EdgeS003G006082F02LogArgument = N3.frac (608534160147864236921592672438591611703486041) (25475898858682115980209165386272176025000000) := rfl
  have hInt2 : (25475898858682115980209165386272176025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (11538582020957792700902120548874416690691561 : Int) * 608534160147864236921592672438591611703486041 + (-275618197354706770108485991792720101928041072 : Int) * 25475898858682115980209165386272176025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G006082F02LogArgument.num = (608534160147864236921592672438591611703486041 : Int) ∧ q11EdgeS003G006082F02LogArgument.den = (25475898858682115980209165386272176025000000 : Nat) := N3.canonical hInt2 (11538582020957792700902120548874416690691561) (-275618197354706770108485991792720101928041072) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 608534160147864236921592672438591611703486041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (608534160147864236921592672438591611703486041 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 608534160147864236921592672438591611703486041 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25475898858682115980209165386272176025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25475898858682115980209165386272176025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25475898858682115980209165386272176025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (407614381738913855683346646180354816400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (608534160147864236921592672438591611703486041 : Int) * 1 * (407614381738913855683346646180354816400000000 : Int) = (608534160147864236921592672438591611703486041 : Int) * 25475898858682115980209165386272176025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G006082F02LogArgument / pow2z (4 : Int)) = N3.frac (608534160147864236921592672438591611703486041) (407614381738913855683346646180354816400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (407614381738913855683346646180354816400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 407614381738913855683346646180354816399999999 rfl
  have hInt41 : (4 : Int) * 407614381738913855683346646180354816400000000 < (608534160147864236921592672438591611703486041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195144953487937288031391432594355569510458122 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G006082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G006082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G006082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 608534160147864236921592672438591611703486041 : Int) - (Nat.log2 25475898858682115980209165386272176025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G006082F02LogArgument (4) he hBridge42
theorem q11EdgeS003G006082F02LogDown_exact : rdn (q11EdgeS003G006082F02LogArgument / pow2z q11EdgeS003G006082F02LogK) = q11EdgeS003G006082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G006082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G006082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G006082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082F02LogArgument = N3.frac (608534160147864236921592672438591611703486041) (25475898858682115980209165386272176025000000) := rfl
  have hInt10 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (815228763477827711366693292360709632800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (608534160147864236921592672438591611703486041 : Int) * 1 * (815228763477827711366693292360709632800000000 : Int) = (608534160147864236921592672438591611703486041 : Int) * 25475898858682115980209165386272176025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082F02LogArgument / pow2z q11EdgeS003G006082F02LogK) = N3.frac (608534160147864236921592672438591611703486041) (815228763477827711366693292360709632800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (815228763477827711366693292360709632800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (820739423038 : Int) * 815228763477827711366693292360709632800000000 ≤ (608534160147864236921592672438591611703486041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 704793854848631333356357380478428747203874816 rfl
  have hInt18 : (608534160147864236921592672438591611703486041 : Int) * 1099511627776 < ((820739423038 : Int)+1) * 815228763477827711366693292360709632800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110434908629196378010335911882280885596125183 rfl
  have hBridge19 : (rdn (q11EdgeS003G006082F02LogArgument / pow2z q11EdgeS003G006082F02LogK)) = N3.frac (820739423038) 1099511627776 := root129_rdn_cert (820739423038 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G006082F02LogDown = N3.frac (410369711519) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (820739423038 : Int) * 549755813888 = (410369711519 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G006082F02LogArgument / pow2z q11EdgeS003G006082F02LogK)) = q11EdgeS003G006082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G006082F02LogUp_exact : rup (q11EdgeS003G006082F02LogArgument / pow2z q11EdgeS003G006082F02LogK) = q11EdgeS003G006082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G006082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G006082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G006082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082F02LogArgument = N3.frac (608534160147864236921592672438591611703486041) (25475898858682115980209165386272176025000000) := rfl
  have hInt10 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (815228763477827711366693292360709632800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (608534160147864236921592672438591611703486041 : Int) * 1 * (815228763477827711366693292360709632800000000 : Int) = (608534160147864236921592672438591611703486041 : Int) * 25475898858682115980209165386272176025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082F02LogArgument / pow2z q11EdgeS003G006082F02LogK) = N3.frac (608534160147864236921592672438591611703486041) (815228763477827711366693292360709632800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (815228763477827711366693292360709632800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((820739423039 : Int)-1) * 815228763477827711366693292360709632800000000 < (608534160147864236921592672438591611703486041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 704793854848631333356357380478428747203874815 rfl
  have hInt18 : (608534160147864236921592672438591611703486041 : Int) * 1099511627776 ≤ (820739423039 : Int) * 815228763477827711366693292360709632800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 110434908629196378010335911882280885596125184 rfl
  have hBridge19 : (rup (q11EdgeS003G006082F02LogArgument / pow2z q11EdgeS003G006082F02LogK)) = N3.frac (820739423039) 1099511627776 := root129_rup_cert (820739423039 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G006082F02LogUp = N3.frac (820739423039) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (820739423039 : Int) * 1099511627776 = (820739423039 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G006082F02LogArgument / pow2z q11EdgeS003G006082F02LogK)) = q11EdgeS003G006082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G006082F02LogY_exact : logCoordinate q11EdgeS003G006082F02LogDown = q11EdgeS003G006082F02LogY := by
  have hBridge1 : q11EdgeS003G006082F02LogDown = N3.frac (410369711519) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((410369711519 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-139386102369 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G006082F02LogDown - (1 : Rat)) = N3.frac (-139386102369) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((410369711519 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (960125525407 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G006082F02LogDown + (1 : Rat)) = N3.frac (960125525407) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (960125525407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (960125525407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-139386102369 : Int) * 549755813888 * (960125525407 : Int) = (-139386102369 : Int) * 549755813888 * (960125525407 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G006082F02LogDown - (1 : Rat)) / (q11EdgeS003G006082F02LogDown + (1 : Rat))) = N3.frac (-139386102369) (960125525407) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G006082F02LogDown = ((q11EdgeS003G006082F02LogDown - (1 : Rat)) / (q11EdgeS003G006082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G006082F02LogDown = N3.frac (-139386102369) (960125525407) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G006082F02LogY = N3.frac (-139386102369) (960125525407) := rfl
  have hInt23 : (960125525407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (960125525407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-139386102369 : Int) * 960125525407 = (-139386102369 : Int) * 960125525407 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G006082F02LogDown = q11EdgeS003G006082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G006082F02LogH0 : Rat := ((258119100873819051009926375519094877549866800428628938217413692125106372014575949791667922219529639687950387630115749715468 : Rat) / 256295444707911818288609269524609225041848561024431652453018868953817002114030463415556760551570770400409104428790603500865)
def q11EdgeS003G006082F02LogH1 : Rat := ((281595211744841754148924981268433858114423490075903859520730497552563492713586378028071413667172769 : Rat) / 834076932634911149922926582006017124479359392282269410658190614682172215484457247809824727891873155)
def q11EdgeS003G006082F02LogH2 : Rat := ((61242850985090983480128857508273766244114536515189400202228676945602788448 : Rat) / 301598254808582634490022471921867696719799558223926641064099266638313212865)
def q11EdgeS003G006082F02LogH3 : Rat := ((9503571668278952145255762706696092352575604341175 : Rat) / 65433897338147378378370976056434201829632521622477)
def q11EdgeS003G006082F02LogH4 : Rat := ((10315107639721337954381588 : Rat) / 91262261429268712449049251)
def q11EdgeS003G006082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G006082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G006082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G006082F02LogP1 : Rat := ((19428485533621347412161 : Rat) / 921841024538067802515649)
def q11EdgeS003G006082F02LogP2 : Rat := ((377466050130133972505660026140225171610689921 : Rat) / 849790874521394524394428260473171452332889891201)
def q11EdgeS003G006082F02LogP3 : Rat := ((7333593694386498205605028619582389158168223961983547199577155529281 : Rat) / 783372090411902946727331095900955056415063787594614652114543549709904449)
def q11EdgeS003G006082F02LogP4 : Rat := ((142480619000844813161975036220198962899113247657658738024887377414843330573345161610986241 : Rat) / 722144530419836493439763274464084090458319820157809013556874991066815770982214067367813617222401)
def q11EdgeS003G006082F02LogP5 : Rat := ((2768182645079328331194792307042239293550130339199368994921319957782427407875960089375591425702568075632327076801 : Rat) / 665702453786783943606777323440543441667139119543978318059789270009914291205273930949498079354729273767296375139715853249)
def q11EdgeS003G006082F02LogP6 : Rat := ((53781596474345407242884087541453775063843413826565205625343396334678563363115173897083632048798030221089467613838488572817631248376961 : Rat) / 613671832036314644679560078958501749846907200509024932587496109677972473183535292875542570938001394754219321932496020570918847582663328709993601)
theorem q11EdgeS003G006082F02LogH6_exact : hsum (q11EdgeS003G006082F02LogY ^ 2) 6 0 = q11EdgeS003G006082F02LogH6 := by
  have hBridge1 : q11EdgeS003G006082F02LogY = N3.frac (-139386102369) (960125525407) := rfl
  have hInt2 : (960125525407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (960125525407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (921841024538067802515649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-139386102369 : Int) * (-139386102369 : Int) * (921841024538067802515649 : Int) = (19428485533621347412161 : Int) * 960125525407 * 960125525407 := rfl
  have hBridge6 : (q11EdgeS003G006082F02LogY * q11EdgeS003G006082F02LogY) = N3.frac (19428485533621347412161) (921841024538067802515649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F02LogY ^ 2) = (q11EdgeS003G006082F02LogY * q11EdgeS003G006082F02LogY) := pow_two q11EdgeS003G006082F02LogY
  have hBridge8 : (q11EdgeS003G006082F02LogY ^ 2) = N3.frac (19428485533621347412161) (921841024538067802515649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G006082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G006082F02LogH5_exact : hsum (q11EdgeS003G006082F02LogY ^ 2) 5 1 = q11EdgeS003G006082F02LogH5 := by
  have hBridge1 : q11EdgeS003G006082F02LogY = N3.frac (-139386102369) (960125525407) := rfl
  have hInt2 : (960125525407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (960125525407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (921841024538067802515649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-139386102369 : Int) * (-139386102369 : Int) * (921841024538067802515649 : Int) = (19428485533621347412161 : Int) * 960125525407 * 960125525407 := rfl
  have hBridge6 : (q11EdgeS003G006082F02LogY * q11EdgeS003G006082F02LogY) = N3.frac (19428485533621347412161) (921841024538067802515649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F02LogY ^ 2) = (q11EdgeS003G006082F02LogY * q11EdgeS003G006082F02LogY) := pow_two q11EdgeS003G006082F02LogY
  have hBridge8 : (q11EdgeS003G006082F02LogY ^ 2) = N3.frac (19428485533621347412161) (921841024538067802515649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (921841024538067802515649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19428485533621347412161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 921841024538067802515649 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G006082F02LogY ^ 2) * q11EdgeS003G006082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G006082F02LogY ^ 2) * q11EdgeS003G006082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G006082F02LogY ^ 2) * q11EdgeS003G006082F02LogH6)) = q11EdgeS003G006082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082F02LogY ^ 2) 5 0 q11EdgeS003G006082F02LogH6 q11EdgeS003G006082F02LogH5 q11EdgeS003G006082F02LogH6_exact hBridge32
theorem q11EdgeS003G006082F02LogH4_exact : hsum (q11EdgeS003G006082F02LogY ^ 2) 4 2 = q11EdgeS003G006082F02LogH4 := by
  have hBridge1 : q11EdgeS003G006082F02LogY = N3.frac (-139386102369) (960125525407) := rfl
  have hInt2 : (960125525407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (960125525407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (921841024538067802515649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-139386102369 : Int) * (-139386102369 : Int) * (921841024538067802515649 : Int) = (19428485533621347412161 : Int) * 960125525407 * 960125525407 := rfl
  have hBridge6 : (q11EdgeS003G006082F02LogY * q11EdgeS003G006082F02LogY) = N3.frac (19428485533621347412161) (921841024538067802515649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F02LogY ^ 2) = (q11EdgeS003G006082F02LogY * q11EdgeS003G006082F02LogY) := pow_two q11EdgeS003G006082F02LogY
  have hBridge8 : (q11EdgeS003G006082F02LogY ^ 2) = N3.frac (19428485533621347412161) (921841024538067802515649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082F02LogH4 = N3.frac (10315107639721337954381588) (91262261429268712449049251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (921841024538067802515649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10140251269918745827672139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19428485533621347412161 : Int) * (1 : Int) * (10140251269918745827672139 : Int) = (19428485533621347412161 : Int) * 921841024538067802515649 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G006082F02LogY ^ 2) * q11EdgeS003G006082F02LogH5) = N3.frac (19428485533621347412161) (10140251269918745827672139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10140251269918745827672139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (91262261429268712449049251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10140251269918745827672139 + (19428485533621347412161 : Int) * 9) * (91262261429268712449049251 : Int) = (10315107639721337954381588 : Int) * 9 * 10140251269918745827672139 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G006082F02LogY ^ 2) * q11EdgeS003G006082F02LogH5)) = N3.frac (10315107639721337954381588) (91262261429268712449049251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91262261429268712449049251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91262261429268712449049251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10315107639721337954381588 : Int) * 91262261429268712449049251 = (10315107639721337954381588 : Int) * 91262261429268712449049251 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G006082F02LogY ^ 2) * q11EdgeS003G006082F02LogH5)) = q11EdgeS003G006082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082F02LogY ^ 2) 4 1 q11EdgeS003G006082F02LogH5 q11EdgeS003G006082F02LogH4 q11EdgeS003G006082F02LogH5_exact hBridge32
theorem q11EdgeS003G006082F02LogH3_exact : hsum (q11EdgeS003G006082F02LogY ^ 2) 3 3 = q11EdgeS003G006082F02LogH3 := by
  have hBridge1 : q11EdgeS003G006082F02LogY = N3.frac (-139386102369) (960125525407) := rfl
  have hInt2 : (960125525407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (960125525407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (921841024538067802515649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-139386102369 : Int) * (-139386102369 : Int) * (921841024538067802515649 : Int) = (19428485533621347412161 : Int) * 960125525407 * 960125525407 := rfl
  have hBridge6 : (q11EdgeS003G006082F02LogY * q11EdgeS003G006082F02LogY) = N3.frac (19428485533621347412161) (921841024538067802515649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F02LogY ^ 2) = (q11EdgeS003G006082F02LogY * q11EdgeS003G006082F02LogY) := pow_two q11EdgeS003G006082F02LogY
  have hBridge8 : (q11EdgeS003G006082F02LogY ^ 2) = N3.frac (19428485533621347412161) (921841024538067802515649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082F02LogH3 = N3.frac (9503571668278952145255762706696092352575604341175) (65433897338147378378370976056434201829632521622477) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082F02LogH4 = N3.frac (10315107639721337954381588) (91262261429268712449049251) := rfl
  have hInt19 : (921841024538067802515649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91262261429268712449049251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9347699619735339768338710865204885975661788803211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19428485533621347412161 : Int) * (10315107639721337954381588 : Int) * (9347699619735339768338710865204885975661788803211 : Int) = (22267435506230339559578834498743768130545076852 : Int) * 921841024538067802515649 * 91262261429268712449049251 := rfl
  have hBridge23 : ((q11EdgeS003G006082F02LogY ^ 2) * q11EdgeS003G006082F02LogH4) = N3.frac (22267435506230339559578834498743768130545076852) (9347699619735339768338710865204885975661788803211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9347699619735339768338710865204885975661788803211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (65433897338147378378370976056434201829632521622477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9347699619735339768338710865204885975661788803211 + (22267435506230339559578834498743768130545076852 : Int) * 7) * (65433897338147378378370976056434201829632521622477 : Int) = (9503571668278952145255762706696092352575604341175 : Int) * 7 * 9347699619735339768338710865204885975661788803211 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G006082F02LogY ^ 2) * q11EdgeS003G006082F02LogH4)) = N3.frac (9503571668278952145255762706696092352575604341175) (65433897338147378378370976056434201829632521622477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (65433897338147378378370976056434201829632521622477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (65433897338147378378370976056434201829632521622477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9503571668278952145255762706696092352575604341175 : Int) * 65433897338147378378370976056434201829632521622477 = (9503571668278952145255762706696092352575604341175 : Int) * 65433897338147378378370976056434201829632521622477 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G006082F02LogY ^ 2) * q11EdgeS003G006082F02LogH4)) = q11EdgeS003G006082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082F02LogY ^ 2) 3 2 q11EdgeS003G006082F02LogH4 q11EdgeS003G006082F02LogH3 q11EdgeS003G006082F02LogH4_exact hBridge32
theorem q11EdgeS003G006082F02LogH2_exact : hsum (q11EdgeS003G006082F02LogY ^ 2) 2 4 = q11EdgeS003G006082F02LogH2 := by
  have hBridge1 : q11EdgeS003G006082F02LogY = N3.frac (-139386102369) (960125525407) := rfl
  have hInt2 : (960125525407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (960125525407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (921841024538067802515649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-139386102369 : Int) * (-139386102369 : Int) * (921841024538067802515649 : Int) = (19428485533621347412161 : Int) * 960125525407 * 960125525407 := rfl
  have hBridge6 : (q11EdgeS003G006082F02LogY * q11EdgeS003G006082F02LogY) = N3.frac (19428485533621347412161) (921841024538067802515649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F02LogY ^ 2) = (q11EdgeS003G006082F02LogY * q11EdgeS003G006082F02LogY) := pow_two q11EdgeS003G006082F02LogY
  have hBridge8 : (q11EdgeS003G006082F02LogY ^ 2) = N3.frac (19428485533621347412161) (921841024538067802515649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082F02LogH2 = N3.frac (61242850985090983480128857508273766244114536515189400202228676945602788448) (301598254808582634490022471921867696719799558223926641064099266638313212865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082F02LogH3 = N3.frac (9503571668278952145255762706696092352575604341175) (65433897338147378378370976056434201829632521622477) := rfl
  have hInt19 : (921841024538067802515649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (65433897338147378378370976056434201829632521622477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60319650961716526898004494384373539343959911644785328212819853327662642573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19428485533621347412161 : Int) * (9503571668278952145255762706696092352575604341175 : Int) * (60319650961716526898004494384373539343959911644785328212819853327662642573 : Int) = (184640004674891316424872624780045380030924974080814397881764723588029175 : Int) * 921841024538067802515649 * 65433897338147378378370976056434201829632521622477 := rfl
  have hBridge23 : ((q11EdgeS003G006082F02LogY ^ 2) * q11EdgeS003G006082F02LogH3) = N3.frac (184640004674891316424872624780045380030924974080814397881764723588029175) (60319650961716526898004494384373539343959911644785328212819853327662642573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60319650961716526898004494384373539343959911644785328212819853327662642573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (301598254808582634490022471921867696719799558223926641064099266638313212865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 60319650961716526898004494384373539343959911644785328212819853327662642573 + (184640004674891316424872624780045380030924974080814397881764723588029175 : Int) * 5) * (301598254808582634490022471921867696719799558223926641064099266638313212865 : Int) = (61242850985090983480128857508273766244114536515189400202228676945602788448 : Int) * 5 * 60319650961716526898004494384373539343959911644785328212819853327662642573 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G006082F02LogY ^ 2) * q11EdgeS003G006082F02LogH3)) = N3.frac (61242850985090983480128857508273766244114536515189400202228676945602788448) (301598254808582634490022471921867696719799558223926641064099266638313212865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (301598254808582634490022471921867696719799558223926641064099266638313212865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (301598254808582634490022471921867696719799558223926641064099266638313212865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (61242850985090983480128857508273766244114536515189400202228676945602788448 : Int) * 301598254808582634490022471921867696719799558223926641064099266638313212865 = (61242850985090983480128857508273766244114536515189400202228676945602788448 : Int) * 301598254808582634490022471921867696719799558223926641064099266638313212865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G006082F02LogY ^ 2) * q11EdgeS003G006082F02LogH3)) = q11EdgeS003G006082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082F02LogY ^ 2) 2 3 q11EdgeS003G006082F02LogH3 q11EdgeS003G006082F02LogH2 q11EdgeS003G006082F02LogH3_exact hBridge32
theorem q11EdgeS003G006082F02LogH1_exact : hsum (q11EdgeS003G006082F02LogY ^ 2) 1 5 = q11EdgeS003G006082F02LogH1 := by
  have hBridge1 : q11EdgeS003G006082F02LogY = N3.frac (-139386102369) (960125525407) := rfl
  have hInt2 : (960125525407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (960125525407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (921841024538067802515649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-139386102369 : Int) * (-139386102369 : Int) * (921841024538067802515649 : Int) = (19428485533621347412161 : Int) * 960125525407 * 960125525407 := rfl
  have hBridge6 : (q11EdgeS003G006082F02LogY * q11EdgeS003G006082F02LogY) = N3.frac (19428485533621347412161) (921841024538067802515649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F02LogY ^ 2) = (q11EdgeS003G006082F02LogY * q11EdgeS003G006082F02LogY) := pow_two q11EdgeS003G006082F02LogY
  have hBridge8 : (q11EdgeS003G006082F02LogY ^ 2) = N3.frac (19428485533621347412161) (921841024538067802515649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082F02LogH1 = N3.frac (281595211744841754148924981268433858114423490075903859520730497552563492713586378028071413667172769) (834076932634911149922926582006017124479359392282269410658190614682172215484457247809824727891873155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082F02LogH2 = N3.frac (61242850985090983480128857508273766244114536515189400202228676945602788448) (301598254808582634490022471921867696719799558223926641064099266638313212865) := rfl
  have hInt19 : (921841024538067802515649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (301598254808582634490022471921867696719799558223926641064099266638313212865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (278025644211637049974308860668672374826453130760756470219396871560724071828152415936608242630624385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19428485533621347412161 : Int) * (61242850985090983480128857508273766244114536515189400202228676945602788448 : Int) * (278025644211637049974308860668672374826453130760756470219396871560724071828152415936608242630624385 : Int) = (1189855844401568058205373533253827762656786438382463100444541997279806961811320697154390345516128 : Int) * 921841024538067802515649 * 301598254808582634490022471921867696719799558223926641064099266638313212865 := rfl
  have hBridge23 : ((q11EdgeS003G006082F02LogY ^ 2) * q11EdgeS003G006082F02LogH2) = N3.frac (1189855844401568058205373533253827762656786438382463100444541997279806961811320697154390345516128) (278025644211637049974308860668672374826453130760756470219396871560724071828152415936608242630624385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (278025644211637049974308860668672374826453130760756470219396871560724071828152415936608242630624385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (834076932634911149922926582006017124479359392282269410658190614682172215484457247809824727891873155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 278025644211637049974308860668672374826453130760756470219396871560724071828152415936608242630624385 + (1189855844401568058205373533253827762656786438382463100444541997279806961811320697154390345516128 : Int) * 3) * (834076932634911149922926582006017124479359392282269410658190614682172215484457247809824727891873155 : Int) = (281595211744841754148924981268433858114423490075903859520730497552563492713586378028071413667172769 : Int) * 3 * 278025644211637049974308860668672374826453130760756470219396871560724071828152415936608242630624385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G006082F02LogY ^ 2) * q11EdgeS003G006082F02LogH2)) = N3.frac (281595211744841754148924981268433858114423490075903859520730497552563492713586378028071413667172769) (834076932634911149922926582006017124479359392282269410658190614682172215484457247809824727891873155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (834076932634911149922926582006017124479359392282269410658190614682172215484457247809824727891873155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (834076932634911149922926582006017124479359392282269410658190614682172215484457247809824727891873155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (281595211744841754148924981268433858114423490075903859520730497552563492713586378028071413667172769 : Int) * 834076932634911149922926582006017124479359392282269410658190614682172215484457247809824727891873155 = (281595211744841754148924981268433858114423490075903859520730497552563492713586378028071413667172769 : Int) * 834076932634911149922926582006017124479359392282269410658190614682172215484457247809824727891873155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G006082F02LogY ^ 2) * q11EdgeS003G006082F02LogH2)) = q11EdgeS003G006082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082F02LogY ^ 2) 1 4 q11EdgeS003G006082F02LogH2 q11EdgeS003G006082F02LogH1 q11EdgeS003G006082F02LogH2_exact hBridge32
theorem q11EdgeS003G006082F02LogH0_exact : hsum (q11EdgeS003G006082F02LogY ^ 2) 0 6 = q11EdgeS003G006082F02LogH0 := by
  have hBridge1 : q11EdgeS003G006082F02LogY = N3.frac (-139386102369) (960125525407) := rfl
  have hInt2 : (960125525407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (960125525407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (921841024538067802515649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-139386102369 : Int) * (-139386102369 : Int) * (921841024538067802515649 : Int) = (19428485533621347412161 : Int) * 960125525407 * 960125525407 := rfl
  have hBridge6 : (q11EdgeS003G006082F02LogY * q11EdgeS003G006082F02LogY) = N3.frac (19428485533621347412161) (921841024538067802515649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F02LogY ^ 2) = (q11EdgeS003G006082F02LogY * q11EdgeS003G006082F02LogY) := pow_two q11EdgeS003G006082F02LogY
  have hBridge8 : (q11EdgeS003G006082F02LogY ^ 2) = N3.frac (19428485533621347412161) (921841024538067802515649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082F02LogH0 = N3.frac (258119100873819051009926375519094877549866800428628938217413692125106372014575949791667922219529639687950387630115749715468) (256295444707911818288609269524609225041848561024431652453018868953817002114030463415556760551570770400409104428790603500865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082F02LogH1 = N3.frac (281595211744841754148924981268433858114423490075903859520730497552563492713586378028071413667172769) (834076932634911149922926582006017124479359392282269410658190614682172215484457247809824727891873155) := rfl
  have hInt19 : (921841024538067802515649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (834076932634911149922926582006017124479359392282269410658190614682172215484457247809824727891873155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (256295444707911818288609269524609225041848561024431652453018868953817002114030463415556760551570770400409104428790603500865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19428485533621347412161 : Int) * (281595211744841754148924981268433858114423490075903859520730497552563492713586378028071413667172769 : Int) * (256295444707911818288609269524609225041848561024431652453018868953817002114030463415556760551570770400409104428790603500865 : Int) = (1823656165907232721317105994485652508018239404197285764394823171289369900545486376111161667958869287541283201325146214603 : Int) * 921841024538067802515649 * 834076932634911149922926582006017124479359392282269410658190614682172215484457247809824727891873155 := rfl
  have hBridge23 : ((q11EdgeS003G006082F02LogY ^ 2) * q11EdgeS003G006082F02LogH1) = N3.frac (1823656165907232721317105994485652508018239404197285764394823171289369900545486376111161667958869287541283201325146214603) (256295444707911818288609269524609225041848561024431652453018868953817002114030463415556760551570770400409104428790603500865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (256295444707911818288609269524609225041848561024431652453018868953817002114030463415556760551570770400409104428790603500865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (256295444707911818288609269524609225041848561024431652453018868953817002114030463415556760551570770400409104428790603500865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 256295444707911818288609269524609225041848561024431652453018868953817002114030463415556760551570770400409104428790603500865 + (1823656165907232721317105994485652508018239404197285764394823171289369900545486376111161667958869287541283201325146214603 : Int) * 1) * (256295444707911818288609269524609225041848561024431652453018868953817002114030463415556760551570770400409104428790603500865 : Int) = (258119100873819051009926375519094877549866800428628938217413692125106372014575949791667922219529639687950387630115749715468 : Int) * 1 * 256295444707911818288609269524609225041848561024431652453018868953817002114030463415556760551570770400409104428790603500865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G006082F02LogY ^ 2) * q11EdgeS003G006082F02LogH1)) = N3.frac (258119100873819051009926375519094877549866800428628938217413692125106372014575949791667922219529639687950387630115749715468) (256295444707911818288609269524609225041848561024431652453018868953817002114030463415556760551570770400409104428790603500865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (256295444707911818288609269524609225041848561024431652453018868953817002114030463415556760551570770400409104428790603500865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (256295444707911818288609269524609225041848561024431652453018868953817002114030463415556760551570770400409104428790603500865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (258119100873819051009926375519094877549866800428628938217413692125106372014575949791667922219529639687950387630115749715468 : Int) * 256295444707911818288609269524609225041848561024431652453018868953817002114030463415556760551570770400409104428790603500865 = (258119100873819051009926375519094877549866800428628938217413692125106372014575949791667922219529639687950387630115749715468 : Int) * 256295444707911818288609269524609225041848561024431652453018868953817002114030463415556760551570770400409104428790603500865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G006082F02LogY ^ 2) * q11EdgeS003G006082F02LogH1)) = q11EdgeS003G006082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082F02LogY ^ 2) 0 5 q11EdgeS003G006082F02LogH1 q11EdgeS003G006082F02LogH0 q11EdgeS003G006082F02LogH1_exact hBridge32
theorem q11EdgeS003G006082F02LogP0_exact : (q11EdgeS003G006082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G006082F02LogP0 := by
  have hBridge1 : q11EdgeS003G006082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G006082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G006082F02LogP1_exact : (q11EdgeS003G006082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G006082F02LogP1 := by
  have hBridge1 : q11EdgeS003G006082F02LogP1 = N3.frac (19428485533621347412161) (921841024538067802515649) := rfl
  have hBridge2 : q11EdgeS003G006082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G006082F02LogY = N3.frac (-139386102369) (960125525407) := rfl
  have hInt4 : (960125525407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (960125525407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (921841024538067802515649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-139386102369 : Int) * (-139386102369 : Int) * (921841024538067802515649 : Int) = (19428485533621347412161 : Int) * 960125525407 * 960125525407 := rfl
  have hBridge8 : (q11EdgeS003G006082F02LogY * q11EdgeS003G006082F02LogY) = N3.frac (19428485533621347412161) (921841024538067802515649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082F02LogY ^ 2) = (q11EdgeS003G006082F02LogY * q11EdgeS003G006082F02LogY) := pow_two q11EdgeS003G006082F02LogY
  have hBridge10 : (q11EdgeS003G006082F02LogY ^ 2) = N3.frac (19428485533621347412161) (921841024538067802515649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (921841024538067802515649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (921841024538067802515649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (19428485533621347412161 : Int) * (921841024538067802515649 : Int) = (19428485533621347412161 : Int) * 1 * 921841024538067802515649 := rfl
  have hBridge15 : (q11EdgeS003G006082F02LogP0 * (q11EdgeS003G006082F02LogY ^ 2)) = N3.frac (19428485533621347412161) (921841024538067802515649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (921841024538067802515649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (921841024538067802515649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19428485533621347412161 : Int) * 921841024538067802515649 = (19428485533621347412161 : Int) * 921841024538067802515649 := rfl
  have hBridge19 : (q11EdgeS003G006082F02LogP0 * (q11EdgeS003G006082F02LogY ^ 2)) = q11EdgeS003G006082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082F02LogY ^ 2) 0 q11EdgeS003G006082F02LogP0 q11EdgeS003G006082F02LogP1 q11EdgeS003G006082F02LogP0_exact hBridge19
theorem q11EdgeS003G006082F02LogP2_exact : (q11EdgeS003G006082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G006082F02LogP2 := by
  have hBridge1 : q11EdgeS003G006082F02LogP2 = N3.frac (377466050130133972505660026140225171610689921) (849790874521394524394428260473171452332889891201) := rfl
  have hBridge2 : q11EdgeS003G006082F02LogP1 = N3.frac (19428485533621347412161) (921841024538067802515649) := rfl
  have hBridge3 : q11EdgeS003G006082F02LogY = N3.frac (-139386102369) (960125525407) := rfl
  have hInt4 : (960125525407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (960125525407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (921841024538067802515649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-139386102369 : Int) * (-139386102369 : Int) * (921841024538067802515649 : Int) = (19428485533621347412161 : Int) * 960125525407 * 960125525407 := rfl
  have hBridge8 : (q11EdgeS003G006082F02LogY * q11EdgeS003G006082F02LogY) = N3.frac (19428485533621347412161) (921841024538067802515649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082F02LogY ^ 2) = (q11EdgeS003G006082F02LogY * q11EdgeS003G006082F02LogY) := pow_two q11EdgeS003G006082F02LogY
  have hBridge10 : (q11EdgeS003G006082F02LogY ^ 2) = N3.frac (19428485533621347412161) (921841024538067802515649) := hBridge9.trans hBridge8
  have hInt11 : (921841024538067802515649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (921841024538067802515649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (849790874521394524394428260473171452332889891201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19428485533621347412161 : Int) * (19428485533621347412161 : Int) * (849790874521394524394428260473171452332889891201 : Int) = (377466050130133972505660026140225171610689921 : Int) * 921841024538067802515649 * 921841024538067802515649 := rfl
  have hBridge15 : (q11EdgeS003G006082F02LogP1 * (q11EdgeS003G006082F02LogY ^ 2)) = N3.frac (377466050130133972505660026140225171610689921) (849790874521394524394428260473171452332889891201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (849790874521394524394428260473171452332889891201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (849790874521394524394428260473171452332889891201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (377466050130133972505660026140225171610689921 : Int) * 849790874521394524394428260473171452332889891201 = (377466050130133972505660026140225171610689921 : Int) * 849790874521394524394428260473171452332889891201 := rfl
  have hBridge19 : (q11EdgeS003G006082F02LogP1 * (q11EdgeS003G006082F02LogY ^ 2)) = q11EdgeS003G006082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082F02LogY ^ 2) 1 q11EdgeS003G006082F02LogP1 q11EdgeS003G006082F02LogP2 q11EdgeS003G006082F02LogP1_exact hBridge19
theorem q11EdgeS003G006082F02LogP3_exact : (q11EdgeS003G006082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G006082F02LogP3 := by
  have hBridge1 : q11EdgeS003G006082F02LogP3 = N3.frac (7333593694386498205605028619582389158168223961983547199577155529281) (783372090411902946727331095900955056415063787594614652114543549709904449) := rfl
  have hBridge2 : q11EdgeS003G006082F02LogP2 = N3.frac (377466050130133972505660026140225171610689921) (849790874521394524394428260473171452332889891201) := rfl
  have hBridge3 : q11EdgeS003G006082F02LogY = N3.frac (-139386102369) (960125525407) := rfl
  have hInt4 : (960125525407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (960125525407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (921841024538067802515649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-139386102369 : Int) * (-139386102369 : Int) * (921841024538067802515649 : Int) = (19428485533621347412161 : Int) * 960125525407 * 960125525407 := rfl
  have hBridge8 : (q11EdgeS003G006082F02LogY * q11EdgeS003G006082F02LogY) = N3.frac (19428485533621347412161) (921841024538067802515649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082F02LogY ^ 2) = (q11EdgeS003G006082F02LogY * q11EdgeS003G006082F02LogY) := pow_two q11EdgeS003G006082F02LogY
  have hBridge10 : (q11EdgeS003G006082F02LogY ^ 2) = N3.frac (19428485533621347412161) (921841024538067802515649) := hBridge9.trans hBridge8
  have hInt11 : (849790874521394524394428260473171452332889891201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (921841024538067802515649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (783372090411902946727331095900955056415063787594614652114543549709904449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (377466050130133972505660026140225171610689921 : Int) * (19428485533621347412161 : Int) * (783372090411902946727331095900955056415063787594614652114543549709904449 : Int) = (7333593694386498205605028619582389158168223961983547199577155529281 : Int) * 849790874521394524394428260473171452332889891201 * 921841024538067802515649 := rfl
  have hBridge15 : (q11EdgeS003G006082F02LogP2 * (q11EdgeS003G006082F02LogY ^ 2)) = N3.frac (7333593694386498205605028619582389158168223961983547199577155529281) (783372090411902946727331095900955056415063787594614652114543549709904449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (783372090411902946727331095900955056415063787594614652114543549709904449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (783372090411902946727331095900955056415063787594614652114543549709904449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7333593694386498205605028619582389158168223961983547199577155529281 : Int) * 783372090411902946727331095900955056415063787594614652114543549709904449 = (7333593694386498205605028619582389158168223961983547199577155529281 : Int) * 783372090411902946727331095900955056415063787594614652114543549709904449 := rfl
  have hBridge19 : (q11EdgeS003G006082F02LogP2 * (q11EdgeS003G006082F02LogY ^ 2)) = q11EdgeS003G006082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082F02LogY ^ 2) 2 q11EdgeS003G006082F02LogP2 q11EdgeS003G006082F02LogP3 q11EdgeS003G006082F02LogP2_exact hBridge19
theorem q11EdgeS003G006082F02LogP4_exact : (q11EdgeS003G006082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G006082F02LogP4 := by
  have hBridge1 : q11EdgeS003G006082F02LogP4 = N3.frac (142480619000844813161975036220198962899113247657658738024887377414843330573345161610986241) (722144530419836493439763274464084090458319820157809013556874991066815770982214067367813617222401) := rfl
  have hBridge2 : q11EdgeS003G006082F02LogP3 = N3.frac (7333593694386498205605028619582389158168223961983547199577155529281) (783372090411902946727331095900955056415063787594614652114543549709904449) := rfl
  have hBridge3 : q11EdgeS003G006082F02LogY = N3.frac (-139386102369) (960125525407) := rfl
  have hInt4 : (960125525407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (960125525407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (921841024538067802515649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-139386102369 : Int) * (-139386102369 : Int) * (921841024538067802515649 : Int) = (19428485533621347412161 : Int) * 960125525407 * 960125525407 := rfl
  have hBridge8 : (q11EdgeS003G006082F02LogY * q11EdgeS003G006082F02LogY) = N3.frac (19428485533621347412161) (921841024538067802515649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082F02LogY ^ 2) = (q11EdgeS003G006082F02LogY * q11EdgeS003G006082F02LogY) := pow_two q11EdgeS003G006082F02LogY
  have hBridge10 : (q11EdgeS003G006082F02LogY ^ 2) = N3.frac (19428485533621347412161) (921841024538067802515649) := hBridge9.trans hBridge8
  have hInt11 : (783372090411902946727331095900955056415063787594614652114543549709904449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (921841024538067802515649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (722144530419836493439763274464084090458319820157809013556874991066815770982214067367813617222401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7333593694386498205605028619582389158168223961983547199577155529281 : Int) * (19428485533621347412161 : Int) * (722144530419836493439763274464084090458319820157809013556874991066815770982214067367813617222401 : Int) = (142480619000844813161975036220198962899113247657658738024887377414843330573345161610986241 : Int) * 783372090411902946727331095900955056415063787594614652114543549709904449 * 921841024538067802515649 := rfl
  have hBridge15 : (q11EdgeS003G006082F02LogP3 * (q11EdgeS003G006082F02LogY ^ 2)) = N3.frac (142480619000844813161975036220198962899113247657658738024887377414843330573345161610986241) (722144530419836493439763274464084090458319820157809013556874991066815770982214067367813617222401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (722144530419836493439763274464084090458319820157809013556874991066815770982214067367813617222401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (722144530419836493439763274464084090458319820157809013556874991066815770982214067367813617222401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (142480619000844813161975036220198962899113247657658738024887377414843330573345161610986241 : Int) * 722144530419836493439763274464084090458319820157809013556874991066815770982214067367813617222401 = (142480619000844813161975036220198962899113247657658738024887377414843330573345161610986241 : Int) * 722144530419836493439763274464084090458319820157809013556874991066815770982214067367813617222401 := rfl
  have hBridge19 : (q11EdgeS003G006082F02LogP3 * (q11EdgeS003G006082F02LogY ^ 2)) = q11EdgeS003G006082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082F02LogY ^ 2) 3 q11EdgeS003G006082F02LogP3 q11EdgeS003G006082F02LogP4 q11EdgeS003G006082F02LogP3_exact hBridge19
theorem q11EdgeS003G006082F02LogP5_exact : (q11EdgeS003G006082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G006082F02LogP5 := by
  have hBridge1 : q11EdgeS003G006082F02LogP5 = N3.frac (2768182645079328331194792307042239293550130339199368994921319957782427407875960089375591425702568075632327076801) (665702453786783943606777323440543441667139119543978318059789270009914291205273930949498079354729273767296375139715853249) := rfl
  have hBridge2 : q11EdgeS003G006082F02LogP4 = N3.frac (142480619000844813161975036220198962899113247657658738024887377414843330573345161610986241) (722144530419836493439763274464084090458319820157809013556874991066815770982214067367813617222401) := rfl
  have hBridge3 : q11EdgeS003G006082F02LogY = N3.frac (-139386102369) (960125525407) := rfl
  have hInt4 : (960125525407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (960125525407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (921841024538067802515649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-139386102369 : Int) * (-139386102369 : Int) * (921841024538067802515649 : Int) = (19428485533621347412161 : Int) * 960125525407 * 960125525407 := rfl
  have hBridge8 : (q11EdgeS003G006082F02LogY * q11EdgeS003G006082F02LogY) = N3.frac (19428485533621347412161) (921841024538067802515649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082F02LogY ^ 2) = (q11EdgeS003G006082F02LogY * q11EdgeS003G006082F02LogY) := pow_two q11EdgeS003G006082F02LogY
  have hBridge10 : (q11EdgeS003G006082F02LogY ^ 2) = N3.frac (19428485533621347412161) (921841024538067802515649) := hBridge9.trans hBridge8
  have hInt11 : (722144530419836493439763274464084090458319820157809013556874991066815770982214067367813617222401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (921841024538067802515649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (665702453786783943606777323440543441667139119543978318059789270009914291205273930949498079354729273767296375139715853249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (142480619000844813161975036220198962899113247657658738024887377414843330573345161610986241 : Int) * (19428485533621347412161 : Int) * (665702453786783943606777323440543441667139119543978318059789270009914291205273930949498079354729273767296375139715853249 : Int) = (2768182645079328331194792307042239293550130339199368994921319957782427407875960089375591425702568075632327076801 : Int) * 722144530419836493439763274464084090458319820157809013556874991066815770982214067367813617222401 * 921841024538067802515649 := rfl
  have hBridge15 : (q11EdgeS003G006082F02LogP4 * (q11EdgeS003G006082F02LogY ^ 2)) = N3.frac (2768182645079328331194792307042239293550130339199368994921319957782427407875960089375591425702568075632327076801) (665702453786783943606777323440543441667139119543978318059789270009914291205273930949498079354729273767296375139715853249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (665702453786783943606777323440543441667139119543978318059789270009914291205273930949498079354729273767296375139715853249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (665702453786783943606777323440543441667139119543978318059789270009914291205273930949498079354729273767296375139715853249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2768182645079328331194792307042239293550130339199368994921319957782427407875960089375591425702568075632327076801 : Int) * 665702453786783943606777323440543441667139119543978318059789270009914291205273930949498079354729273767296375139715853249 = (2768182645079328331194792307042239293550130339199368994921319957782427407875960089375591425702568075632327076801 : Int) * 665702453786783943606777323440543441667139119543978318059789270009914291205273930949498079354729273767296375139715853249 := rfl
  have hBridge19 : (q11EdgeS003G006082F02LogP4 * (q11EdgeS003G006082F02LogY ^ 2)) = q11EdgeS003G006082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082F02LogY ^ 2) 4 q11EdgeS003G006082F02LogP4 q11EdgeS003G006082F02LogP5 q11EdgeS003G006082F02LogP4_exact hBridge19
theorem q11EdgeS003G006082F02LogP6_exact : (q11EdgeS003G006082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G006082F02LogP6 := by
  have hBridge1 : q11EdgeS003G006082F02LogP6 = N3.frac (53781596474345407242884087541453775063843413826565205625343396334678563363115173897083632048798030221089467613838488572817631248376961) (613671832036314644679560078958501749846907200509024932587496109677972473183535292875542570938001394754219321932496020570918847582663328709993601) := rfl
  have hBridge2 : q11EdgeS003G006082F02LogP5 = N3.frac (2768182645079328331194792307042239293550130339199368994921319957782427407875960089375591425702568075632327076801) (665702453786783943606777323440543441667139119543978318059789270009914291205273930949498079354729273767296375139715853249) := rfl
  have hBridge3 : q11EdgeS003G006082F02LogY = N3.frac (-139386102369) (960125525407) := rfl
  have hInt4 : (960125525407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (960125525407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (921841024538067802515649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-139386102369 : Int) * (-139386102369 : Int) * (921841024538067802515649 : Int) = (19428485533621347412161 : Int) * 960125525407 * 960125525407 := rfl
  have hBridge8 : (q11EdgeS003G006082F02LogY * q11EdgeS003G006082F02LogY) = N3.frac (19428485533621347412161) (921841024538067802515649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082F02LogY ^ 2) = (q11EdgeS003G006082F02LogY * q11EdgeS003G006082F02LogY) := pow_two q11EdgeS003G006082F02LogY
  have hBridge10 : (q11EdgeS003G006082F02LogY ^ 2) = N3.frac (19428485533621347412161) (921841024538067802515649) := hBridge9.trans hBridge8
  have hInt11 : (665702453786783943606777323440543441667139119543978318059789270009914291205273930949498079354729273767296375139715853249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (921841024538067802515649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (613671832036314644679560078958501749846907200509024932587496109677972473183535292875542570938001394754219321932496020570918847582663328709993601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2768182645079328331194792307042239293550130339199368994921319957782427407875960089375591425702568075632327076801 : Int) * (19428485533621347412161 : Int) * (613671832036314644679560078958501749846907200509024932587496109677972473183535292875542570938001394754219321932496020570918847582663328709993601 : Int) = (53781596474345407242884087541453775063843413826565205625343396334678563363115173897083632048798030221089467613838488572817631248376961 : Int) * 665702453786783943606777323440543441667139119543978318059789270009914291205273930949498079354729273767296375139715853249 * 921841024538067802515649 := rfl
  have hBridge15 : (q11EdgeS003G006082F02LogP5 * (q11EdgeS003G006082F02LogY ^ 2)) = N3.frac (53781596474345407242884087541453775063843413826565205625343396334678563363115173897083632048798030221089467613838488572817631248376961) (613671832036314644679560078958501749846907200509024932587496109677972473183535292875542570938001394754219321932496020570918847582663328709993601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (613671832036314644679560078958501749846907200509024932587496109677972473183535292875542570938001394754219321932496020570918847582663328709993601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (613671832036314644679560078958501749846907200509024932587496109677972473183535292875542570938001394754219321932496020570918847582663328709993601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (53781596474345407242884087541453775063843413826565205625343396334678563363115173897083632048798030221089467613838488572817631248376961 : Int) * 613671832036314644679560078958501749846907200509024932587496109677972473183535292875542570938001394754219321932496020570918847582663328709993601 = (53781596474345407242884087541453775063843413826565205625343396334678563363115173897083632048798030221089467613838488572817631248376961 : Int) * 613671832036314644679560078958501749846907200509024932587496109677972473183535292875542570938001394754219321932496020570918847582663328709993601 := rfl
  have hBridge19 : (q11EdgeS003G006082F02LogP5 * (q11EdgeS003G006082F02LogY ^ 2)) = q11EdgeS003G006082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082F02LogY ^ 2) 5 q11EdgeS003G006082F02LogP5 q11EdgeS003G006082F02LogP6 q11EdgeS003G006082F02LogP5_exact hBridge19
def q11EdgeS003G006082F02LogPositive : QI := ⟨((1744551221953 : Rat) / 549755813888), ((3489102443965 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G006082F02LogPositive_exact : logPos q11EdgeS003G006082F02LogArgument q11EdgeS003G006082F02LogK = q11EdgeS003G006082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G006082F02LogArgument q11EdgeS003G006082F02LogK q11EdgeS003G006082F02LogDown q11EdgeS003G006082F02LogUp q11EdgeS003G006082F02LogY q11EdgeS003G006082F02LogH0 q11EdgeS003G006082F02LogP6 q11EdgeS003G006082F02LogPositive
    q11EdgeS003G006082F02LogDown_exact q11EdgeS003G006082F02LogUp_exact q11EdgeS003G006082F02LogY_exact q11EdgeS003G006082F02LogH0_exact q11EdgeS003G006082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082F02LogDown = N3.frac (410369711519) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G006082F02LogUp = N3.frac (820739423039) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G006082F02LogY = N3.frac (-139386102369) (960125525407) := rfl
  have hBridge7 : q11EdgeS003G006082F02LogH0 = N3.frac (258119100873819051009926375519094877549866800428628938217413692125106372014575949791667922219529639687950387630115749715468) (256295444707911818288609269524609225041848561024431652453018868953817002114030463415556760551570770400409104428790603500865) := rfl
  have hBridge8 : q11EdgeS003G006082F02LogP6 = N3.frac (53781596474345407242884087541453775063843413826565205625343396334678563363115173897083632048798030221089467613838488572817631248376961) (613671832036314644679560078958501749846907200509024932587496109677972473183535292875542570938001394754219321932496020570918847582663328709993601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (410369711519 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 410369711518 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G006082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (960125525407 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 960125525406 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-139386102369 : Int) * 1 < (0 : Int) * 960125525407 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 139386102368 rfl
  have hBridge16 : q11EdgeS003G006082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G006082F02LogY) = N3.frac (139386102369) (960125525407) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-139386102369) (960125525407))
  have hInt18 : (960125525407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (256295444707911818288609269524609225041848561024431652453018868953817002114030463415556760551570770400409104428790603500865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (246075798509604552184175686465645905309663951216109342475015961937568429572863128413265126502007777049836555157438908803852621703977055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-139386102369 : Int) * (258119100873819051009926375519094877549866800428628938217413692125106372014575949791667922219529639687950387630115749715468 : Int) * (246075798509604552184175686465645905309663951216109342475015961937568429572863128413265126502007777049836555157438908803852621703977055 : Int) = (-35978215417792379596052030613257694116389253746859366260688201268972325924637880097786829229744888048574337946004545197159405270743692 : Int) * 960125525407 * 256295444707911818288609269524609225041848561024431652453018868953817002114030463415556760551570770400409104428790603500865 := rfl
  have hBridge22 : (q11EdgeS003G006082F02LogY * q11EdgeS003G006082F02LogH0) = N3.frac (-35978215417792379596052030613257694116389253746859366260688201268972325924637880097786829229744888048574337946004545197159405270743692) (246075798509604552184175686465645905309663951216109342475015961937568429572863128413265126502007777049836555157438908803852621703977055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (246075798509604552184175686465645905309663951216109342475015961937568429572863128413265126502007777049836555157438908803852621703977055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (246075798509604552184175686465645905309663951216109342475015961937568429572863128413265126502007777049836555157438908803852621703977055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-35978215417792379596052030613257694116389253746859366260688201268972325924637880097786829229744888048574337946004545197159405270743692 : Int) * (246075798509604552184175686465645905309663951216109342475015961937568429572863128413265126502007777049836555157438908803852621703977055 : Int) = (-71956430835584759192104061226515388232778507493718732521376402537944651849275760195573658459489776097148675892009090394318810541487384 : Int) * 1 * 246075798509604552184175686465645905309663951216109342475015961937568429572863128413265126502007777049836555157438908803852621703977055 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G006082F02LogY * q11EdgeS003G006082F02LogH0)) = N3.frac (-71956430835584759192104061226515388232778507493718732521376402537944651849275760195573658459489776097148675892009090394318810541487384) (246075798509604552184175686465645905309663951216109342475015961937568429572863128413265126502007777049836555157438908803852621703977055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (960125525407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (613671832036314644679560078958501749846907200509024932587496109677972473183535292875542570938001394754219321932496020570918847582663328709993601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (589201990161342852926931137963653897921290657702699061245832458303131818389825041013857934782044157960893640100549020337590138640063580342074153691732920607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (139386102369 : Int) * (53781596474345407242884087541453775063843413826565205625343396334678563363115173897083632048798030221089467613838488572817631248376961 : Int) * (589201990161342852926931137963653897921290657702699061245832458303131818389825041013857934782044157960893640100549020337590138640063580342074153691732920607 : Int) = (7496407111741358416221635472854233422130377590216047762947649302283645617641024547556135807308091443802332235530201729242995059954364351047120609 : Int) * 960125525407 * 613671832036314644679560078958501749846907200509024932587496109677972473183535292875542570938001394754219321932496020570918847582663328709993601 := rfl
  have hBridge32 : ((-q11EdgeS003G006082F02LogY) * q11EdgeS003G006082F02LogP6) = N3.frac (7496407111741358416221635472854233422130377590216047762947649302283645617641024547556135807308091443802332235530201729242995059954364351047120609) (589201990161342852926931137963653897921290657702699061245832458303131818389825041013857934782044157960893640100549020337590138640063580342074153691732920607) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (960125525407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (960125525407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (921841024538067802515649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-139386102369 : Int) * (-139386102369 : Int) * (921841024538067802515649 : Int) = (19428485533621347412161 : Int) * 960125525407 * 960125525407 := rfl
  have hBridge37 : (q11EdgeS003G006082F02LogY * q11EdgeS003G006082F02LogY) = N3.frac (19428485533621347412161) (921841024538067802515649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G006082F02LogY ^ 2) = (q11EdgeS003G006082F02LogY * q11EdgeS003G006082F02LogY) := pow_two q11EdgeS003G006082F02LogY
  have hBridge39 : (q11EdgeS003G006082F02LogY ^ 2) = N3.frac (19428485533621347412161) (921841024538067802515649) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (921841024538067802515649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (921841024538067802515649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 921841024538067802515649 - (19428485533621347412161 : Int) * 1) * (921841024538067802515649 : Int) = (902412539004446455103488 : Int) * 1 * 921841024538067802515649 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G006082F02LogY ^ 2)) = N3.frac (902412539004446455103488) (921841024538067802515649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (589201990161342852926931137963653897921290657702699061245832458303131818389825041013857934782044157960893640100549020337590138640063580342074153691732920607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (921841024538067802515649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (576784119793763181331449072183832473984018193398835882382833316175210277273199127042621067137969586770341303055532213668234163057327046502920785483094032384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (902412539004446455103488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (7496407111741358416221635472854233422130377590216047762947649302283645617641024547556135807308091443802332235530201729242995059954364351047120609 : Int) * 921841024538067802515649 * (576784119793763181331449072183832473984018193398835882382833316175210277273199127042621067137969586770341303055532213668234163057327046502920785483094032384 : Int) = (7496407111741358416221635472854233422130377590216047762947649302283645617641024547556135807308091443802332235530201729242995059954364351047120609 : Int) * 589201990161342852926931137963653897921290657702699061245832458303131818389825041013857934782044157960893640100549020337590138640063580342074153691732920607 * (902412539004446455103488 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G006082F02LogY) * q11EdgeS003G006082F02LogP6) / ((1 : Rat) - (q11EdgeS003G006082F02LogY ^ 2))) = N3.frac (7496407111741358416221635472854233422130377590216047762947649302283645617641024547556135807308091443802332235530201729242995059954364351047120609) (576784119793763181331449072183832473984018193398835882382833316175210277273199127042621067137969586770341303055532213668234163057327046502920785483094032384) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (576784119793763181331449072183832473984018193398835882382833316175210277273199127042621067137969586770341303055532213668234163057327046502920785483094032384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (288392059896881590665724536091916236992009096699417941191416658087605138636599563521310533568984793385170651527766106834117081528663523251460392741547016192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (7496407111741358416221635472854233422130377590216047762947649302283645617641024547556135807308091443802332235530201729242995059954364351047120609 : Int) * (288392059896881590665724536091916236992009096699417941191416658087605138636599563521310533568984793385170651527766106834117081528663523251460392741547016192 : Int) = (7496407111741358416221635472854233422130377590216047762947649302283645617641024547556135807308091443802332235530201729242995059954364351047120609 : Int) * 1 * 576784119793763181331449072183832473984018193398835882382833316175210277273199127042621067137969586770341303055532213668234163057327046502920785483094032384 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G006082F02LogY) * q11EdgeS003G006082F02LogP6) / ((1 : Rat) - (q11EdgeS003G006082F02LogY ^ 2)))) = N3.frac (7496407111741358416221635472854233422130377590216047762947649302283645617641024547556135807308091443802332235530201729242995059954364351047120609) (288392059896881590665724536091916236992009096699417941191416658087605138636599563521310533568984793385170651527766106834117081528663523251460392741547016192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS003G006082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G006082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G006082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G006082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((820739423039 : Int) * 549755813888 - (410369711519 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G006082F02LogUp - q11EdgeS003G006082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (820739423038 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (410369711519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (820739423038 : Int) = (1 : Int) * 1099511627776 * (410369711519 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G006082F02LogUp - q11EdgeS003G006082F02LogDown) / q11EdgeS003G006082F02LogDown) = N3.frac (1) (820739423038) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (246075798509604552184175686465645905309663951216109342475015961937568429572863128413265126502007777049836555157438908803852621703977055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (288392059896881590665724536091916236992009096699417941191416658087605138636599563521310533568984793385170651527766106834117081528663523251460392741547016192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (111030943060299412406303946395387751241923502229275907358695413363727978375090831955704555424059145453290700838189951131135076388535456451812251205495601233920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-71956430835584759192104061226515388232778507493718732521376402537944651849275760195573658459489776097148675892009090394318810541487384 : Int) * 288392059896881590665724536091916236992009096699417941191416658087605138636599563521310533568984793385170651527766106834117081528663523251460392741547016192 - (7496407111741358416221635472854233422130377590216047762947649302283645617641024547556135807308091443802332235530201729242995059954364351047120609 : Int) * 246075798509604552184175686465645905309663951216109342475015961937568429572863128413265126502007777049836555157438908803852621703977055) * (111030943060299412406303946395387751241923502229275907358695413363727978375090831955704555424059145453290700838189951131135076388535456451812251205495601233920 : Int) = (-32467192726905059303704363884434193777321773137935921183457636638372833991326724513805819087221740703320847531477767029790564889231104410763175450823724632161 : Int) * 246075798509604552184175686465645905309663951216109342475015961937568429572863128413265126502007777049836555157438908803852621703977055 * 288392059896881590665724536091916236992009096699417941191416658087605138636599563521310533568984793385170651527766106834117081528663523251460392741547016192 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G006082F02LogY * q11EdgeS003G006082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G006082F02LogY) * q11EdgeS003G006082F02LogP6) / ((1 : Rat) - (q11EdgeS003G006082F02LogY ^ 2))))) = N3.frac (-32467192726905059303704363884434193777321773137935921183457636638372833991326724513805819087221740703320847531477767029790564889231104410763175450823724632161) (111030943060299412406303946395387751241923502229275907358695413363727978375090831955704555424059145453290700838189951131135076388535456451812251205495601233920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G006082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (111030943060299412406303946395387751241923502229275907358695413363727978375090831955704555424059145453290700838189951131135076388535456451812251205495601233920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2117747174459446190000609329135661148870916409097211978124531047129211013318840636362162693482573422494710938228415510771466758509358529125447296247398400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-32467192726905059303704363884434193777321773137935921183457636638372833991326724513805819087221740703320847531477767029790564889231104410763175450823724632161 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 111030943060299412406303946395387751241923502229275907358695413363727978375090831955704555424059145453290700838189951131135076388535456451812251205495601233920) * (2117747174459446190000609329135661148870916409097211978124531047129211013318840636362162693482573422494710938228415510771466758509358529125447296247398400000000000000000000 : Int) = (6720289858987555653677595640035486012471198550148945414442599691978066076368448937134690711289681549897701773345081112538817296628499467681336383510729934970525172172525539 : Int) * 111030943060299412406303946395387751241923502229275907358695413363727978375090831955704555424059145453290700838189951131135076388535456451812251205495601233920 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G006082F02LogY * q11EdgeS003G006082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G006082F02LogY) * q11EdgeS003G006082F02LogP6) / ((1 : Rat) - (q11EdgeS003G006082F02LogY ^ 2))))) + ((q11EdgeS003G006082F02LogK : Rat) * L2.lo)) = N3.frac (6720289858987555653677595640035486012471198550148945414442599691978066076368448937134690711289681549897701773345081112538817296628499467681336383510729934970525172172525539) (2117747174459446190000609329135661148870916409097211978124531047129211013318840636362162693482573422494710938228415510771466758509358529125447296247398400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (246075798509604552184175686465645905309663951216109342475015961937568429572863128413265126502007777049836555157438908803852621703977055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (288392059896881590665724536091916236992009096699417941191416658087605138636599563521310533568984793385170651527766106834117081528663523251460392741547016192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (111030943060299412406303946395387751241923502229275907358695413363727978375090831955704555424059145453290700838189951131135076388535456451812251205495601233920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-71956430835584759192104061226515388232778507493718732521376402537944651849275760195573658459489776097148675892009090394318810541487384 : Int) * 288392059896881590665724536091916236992009096699417941191416658087605138636599563521310533568984793385170651527766106834117081528663523251460392741547016192 + (7496407111741358416221635472854233422130377590216047762947649302283645617641024547556135807308091443802332235530201729242995059954364351047120609 : Int) * 246075798509604552184175686465645905309663951216109342475015961937568429572863128413265126502007777049836555157438908803852621703977055) * (111030943060299412406303946395387751241923502229275907358695413363727978375090831955704555424059145453290700838189951131135076388535456451812251205495601233920 : Int) = (-32467192721132825827663517903943534463224013402895530438991279860903144028568317388222230185603516131693617119749971208432309557713998214598314900517441763231 : Int) * 246075798509604552184175686465645905309663951216109342475015961937568429572863128413265126502007777049836555157438908803852621703977055 * 288392059896881590665724536091916236992009096699417941191416658087605138636599563521310533568984793385170651527766106834117081528663523251460392741547016192 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G006082F02LogY * q11EdgeS003G006082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G006082F02LogY) * q11EdgeS003G006082F02LogP6) / ((1 : Rat) - (q11EdgeS003G006082F02LogY ^ 2))))) = N3.frac (-32467192721132825827663517903943534463224013402895530438991279860903144028568317388222230185603516131693617119749971208432309557713998214598314900517441763231) (111030943060299412406303946395387751241923502229275907358695413363727978375090831955704555424059145453290700838189951131135076388535456451812251205495601233920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (111030943060299412406303946395387751241923502229275907358695413363727978375090831955704555424059145453290700838189951131135076388535456451812251205495601233920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (820739423038 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (111030943060299412406303946395387751241923502229275907358695413363727978375090831955704555424059145453290700838189951131135076388535456451812251205495601233920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-32467192721132825827663517903943534463224013402895530438991279860903144028568317388222230185603516131693617119749971208432309557713998214598314900517441763231 : Int) * 820739423038 + (1 : Int) * 111030943060299412406303946395387751241923502229275907358695413363727978375090831955704555424059145453290700838189951131135076388535456451812251205495601233920) * (111030943060299412406303946395387751241923502229275907358695413363727978375090831955704555424059145453290700838189951131135076388535456451812251205495601233920 : Int) = (-32467192720997544226775730755972493190636711132070401552818693741953991100107538226778706808244255704057978555811832665514357526426897608003442421239439423391 : Int) * 111030943060299412406303946395387751241923502229275907358695413363727978375090831955704555424059145453290700838189951131135076388535456451812251205495601233920 * 820739423038 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G006082F02LogY * q11EdgeS003G006082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G006082F02LogY) * q11EdgeS003G006082F02LogP6) / ((1 : Rat) - (q11EdgeS003G006082F02LogY ^ 2))))) + ((q11EdgeS003G006082F02LogUp - q11EdgeS003G006082F02LogDown) / q11EdgeS003G006082F02LogDown)) = N3.frac (-32467192720997544226775730755972493190636711132070401552818693741953991100107538226778706808244255704057978555811832665514357526426897608003442421239439423391) (111030943060299412406303946395387751241923502229275907358695413363727978375090831955704555424059145453290700838189951131135076388535456451812251205495601233920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G006082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (111030943060299412406303946395387751241923502229275907358695413363727978375090831955704555424059145453290700838189951131135076388535456451812251205495601233920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2117747174459446190000609329135661148870916409097211978124531047129211013318840636362162693482573422494710938228415510771466758509358529125447296247398400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-32467192720997544226775730755972493190636711132070401552818693741953991100107538226778706808244255704057978555811832665514357526426897608003442421239439423391 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 111030943060299412406303946395387751241923502229275907358695413363727978375090831955704555424059145453290700838189951131135076388535456451812251205495601233920) * (2117747174459446190000609329135661148870916409097211978124531047129211013318840636362162693482573422494710938228415510771466758509358529125447296247398400000000000000000000 : Int) = (6720289859100232561741174967499841436374026418378667597419294951216599524168373088628635874460552124067650193922821402065616705865315045348866603762327577697977665001418781 : Int) * 111030943060299412406303946395387751241923502229275907358695413363727978375090831955704555424059145453290700838189951131135076388535456451812251205495601233920 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G006082F02LogY * q11EdgeS003G006082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G006082F02LogY) * q11EdgeS003G006082F02LogP6) / ((1 : Rat) - (q11EdgeS003G006082F02LogY ^ 2))))) + ((q11EdgeS003G006082F02LogUp - q11EdgeS003G006082F02LogDown) / q11EdgeS003G006082F02LogDown)) + ((q11EdgeS003G006082F02LogK : Rat) * L2.hi)) = N3.frac (6720289859100232561741174967499841436374026418378667597419294951216599524168373088628635874460552124067650193922821402065616705865315045348866603762327577697977665001418781) (2117747174459446190000609329135661148870916409097211978124531047129211013318840636362162693482573422494710938228415510771466758509358529125447296247398400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2117747174459446190000609329135661148870916409097211978124531047129211013318840636362162693482573422494710938228415510771466758509358529125447296247398400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3489102443906 : Int) * 2117747174459446190000609329135661148870916409097211978124531047129211013318840636362162693482573422494710938228415510771466758509358529125447296247398400000000000000000000 ≤ (6720289858987555653677595640035486012471198550148945414442599691978066076368448937134690711289681549897701773345081112538817296628499467681336383510729934970525172172525539 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 472974084018472960959334832876818685038135878315840095256228984021237271534774190798514552318033160257181923546115234622520918692029296697936126938608236996213690821771264 rfl
  have hInt115 : (6720289858987555653677595640035486012471198550148945414442599691978066076368448937134690711289681549897701773345081112538817296628499467681336383510729934970525172172525539 : Int) * 1099511627776 < ((3489102443906 : Int)+1) * 2117747174459446190000609329135661148870916409097211978124531047129211013318840636362162693482573422494710938228415510771466758509358529125447296247398400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1644773090440973229041274496258842463832780530781371882868302063107973741784066445563648141164540262237529014682300276148945839817329232427511169308790163003786309178228735 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G006082F02LogY * q11EdgeS003G006082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G006082F02LogY) * q11EdgeS003G006082F02LogP6) / ((1 : Rat) - (q11EdgeS003G006082F02LogY ^ 2))))) + ((q11EdgeS003G006082F02LogK : Rat) * L2.lo))) = N3.frac (3489102443906) 1099511627776 := root129_rdn_cert (3489102443906 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2117747174459446190000609329135661148870916409097211978124531047129211013318840636362162693482573422494710938228415510771466758509358529125447296247398400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3489102443965 : Int)-1) * 2117747174459446190000609329135661148870916409097211978124531047129211013318840636362162693482573422494710938228415510771466758509358529125447296247398400000000000000000000 < (6720289859100232561741174967499841436374026418378667597419294951216599524168373088628635874460552124067650193922821402065616705865315045348866603762327577697977665001418781 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1533208563123400382160768497021240297322857059639866922495641704043128277485285847878908962948502626955427595686758835283714593089140417927917364455279749001589246767661055 rfl
  have hInt119 : (6720289859100232561741174967499841436374026418378667597419294951216599524168373088628635874460552124067650193922821402065616705865315045348866603762327577697977665001418781 : Int) * 1099511627776 ≤ (3489102443965 : Int) * 2117747174459446190000609329135661148870916409097211978124531047129211013318840636362162693482573422494710938228415510771466758509358529125447296247398400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 584538611336045807839840832114420851548059349457345055628889343086082735833554788483253730534070795539283342541656675487752165420218111197529931792118650998410753232338944 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G006082F02LogY * q11EdgeS003G006082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G006082F02LogY) * q11EdgeS003G006082F02LogP6) / ((1 : Rat) - (q11EdgeS003G006082F02LogY ^ 2))))) + ((q11EdgeS003G006082F02LogUp - q11EdgeS003G006082F02LogDown) / q11EdgeS003G006082F02LogDown)) + ((q11EdgeS003G006082F02LogK : Rat) * L2.hi))) = N3.frac (3489102443965) 1099511627776 := root129_rup_cert (3489102443965 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G006082F02LogPositive.lo = N3.frac (1744551221953) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G006082F02LogPositive.hi = N3.frac (3489102443965) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3489102443906 : Int) * 549755813888 = (1744551221953 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G006082F02LogY * q11EdgeS003G006082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G006082F02LogY) * q11EdgeS003G006082F02LogP6) / ((1 : Rat) - (q11EdgeS003G006082F02LogY ^ 2))))) + ((q11EdgeS003G006082F02LogK : Rat) * L2.lo))) = q11EdgeS003G006082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3489102443965 : Int) * 1099511627776 = (3489102443965 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G006082F02LogY * q11EdgeS003G006082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G006082F02LogY) * q11EdgeS003G006082F02LogP6) / ((1 : Rat) - (q11EdgeS003G006082F02LogY ^ 2))))) + ((q11EdgeS003G006082F02LogUp - q11EdgeS003G006082F02LogDown) / q11EdgeS003G006082F02LogDown)) + ((q11EdgeS003G006082F02LogK : Rat) * L2.hi))) = q11EdgeS003G006082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G006082F02LogValue : QI := ⟨((1744551221953 : Rat) / 549755813888), ((3489102443965 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G006082F02LogValue_exact : logI q11EdgeS003G006082F02LogArgument = q11EdgeS003G006082F02LogValue := by
  refine q11LogI082_exact q11EdgeS003G006082F02LogArgument q11EdgeS003G006082F02LogK q11EdgeS003G006082F02LogPositive q11EdgeS003G006082F02LogValue q11EdgeS003G006082F02LogK_exact q11EdgeS003G006082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082F02LogArgument = N3.frac (608534160147864236921592672438591611703486041) (25475898858682115980209165386272176025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25475898858682115980209165386272176025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25475898858682115980209165386272176024999999 rfl
  have hInt7 : (0 : Int) * 25475898858682115980209165386272176025000000 < (608534160147864236921592672438591611703486041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 608534160147864236921592672438591611703486040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G006082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G006082F02LogPositive.lo = N3.frac (1744551221953) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G006082F02LogPositive.hi = N3.frac (3489102443965) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G006082F02LogValue.lo = N3.frac (1744551221953) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G006082F02LogValue.hi = N3.frac (3489102443965) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1744551221953 : Int) * 549755813888 = (1744551221953 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G006082F02LogPositive.lo = q11EdgeS003G006082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3489102443965 : Int) * 1099511627776 = (3489102443965 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G006082F02LogPositive.hi = q11EdgeS003G006082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G006082F02AtanMagnitude : Rat := ((24643299537582547019429 : Rat) / 1114427229050000000000)
def q11EdgeS003G006082F02AtanReduced : Rat := ((1114427229050000000000 : Rat) / 24643299537582547019429)
def q11EdgeS003G006082F02AtanRatio : Rat := ((1114427229050000000000 : Rat) / 24643299537582547019429)
def q11EdgeS003G006082F02AtanDown : Rat := ((49722468973 : Rat) / 1099511627776)
def q11EdgeS003G006082F02AtanUp : Rat := ((24861234487 : Rat) / 549755813888)
def q11EdgeS003G006082F02AtanIndex : Nat := 0
theorem q11EdgeS003G006082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G006082F02AtanArgument = q11EdgeS003G006082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G006082F02AtanArgument = N3.frac (24643299537582547019429) (1114427229050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1114427229050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1114427229049999999999 rfl
  have hInt5 : (0 : Int) * 1114427229050000000000 ≤ (24643299537582547019429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24643299537582547019429 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G006082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G006082F02AtanMagnitude = N3.frac (24643299537582547019429) (1114427229050000000000) := rfl
  have hInt8 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24643299537582547019429 : Int) * 1114427229050000000000 = (24643299537582547019429 : Int) * 1114427229050000000000 := rfl
  have hBridge11 : q11EdgeS003G006082F02AtanArgument = q11EdgeS003G006082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G006082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G006082F02AtanMagnitude = q11EdgeS003G006082F02AtanReduced := by
  have hBridge1 : q11EdgeS003G006082F02AtanMagnitude = N3.frac (24643299537582547019429) (1114427229050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1114427229050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1114427229049999999999 rfl
  have hInt5 : (1 : Int) * 1114427229050000000000 < (24643299537582547019429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23528872308532547019428 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G006082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24643299537582547019429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24643299537582547019429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1114427229050000000000 * (24643299537582547019429 : Int) = (1114427229050000000000 : Int) * 1 * (24643299537582547019429 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G006082F02AtanMagnitude) = N3.frac (1114427229050000000000) (24643299537582547019429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G006082F02AtanReduced = N3.frac (1114427229050000000000) (24643299537582547019429) := rfl
  have hInt14 : (24643299537582547019429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24643299537582547019429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1114427229050000000000 : Int) * 24643299537582547019429 = (1114427229050000000000 : Int) * 24643299537582547019429 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G006082F02AtanMagnitude) = q11EdgeS003G006082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G006082F02AtanIndex_exact : atIdx q11EdgeS003G006082F02AtanReduced = q11EdgeS003G006082F02AtanIndex := by
  have hBridge1 : q11EdgeS003G006082F02AtanReduced = N3.frac (1114427229050000000000) (24643299537582547019429) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24643299537582547019429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24643299537582547019428 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1114427229050000000000 : Int) * 8 < (1 : Int) * 24643299537582547019429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15727881705182547019428 rfl
  have hBridge13 : q11EdgeS003G006082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G006082F02AtanIndex]
theorem q11EdgeS003G006082F02AtanRatio_exact : (q11EdgeS003G006082F02AtanReduced - (q11EdgeS003G006082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G006082F02AtanReduced * ((q11EdgeS003G006082F02AtanIndex : Rat) / 4)) = q11EdgeS003G006082F02AtanRatio := by
  have hBridge1 : q11EdgeS003G006082F02AtanReduced = N3.frac (1114427229050000000000) (24643299537582547019429) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G006082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G006082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G006082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G006082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24643299537582547019429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24643299537582547019429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1114427229050000000000 : Int) * 1 - (0 : Int) * 24643299537582547019429) * (24643299537582547019429 : Int) = (1114427229050000000000 : Int) * 24643299537582547019429 * 1 := rfl
  have hBridge16 : (q11EdgeS003G006082F02AtanReduced - ((q11EdgeS003G006082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1114427229050000000000) (24643299537582547019429) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24643299537582547019429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1114427229050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24643299537582547019429 * 1 := rfl
  have hBridge22 : (q11EdgeS003G006082F02AtanReduced * ((q11EdgeS003G006082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G006082F02AtanReduced * ((q11EdgeS003G006082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24643299537582547019429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24643299537582547019429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1114427229050000000000 : Int) * 1 * (24643299537582547019429 : Int) = (1114427229050000000000 : Int) * 24643299537582547019429 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G006082F02AtanReduced - ((q11EdgeS003G006082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G006082F02AtanReduced * ((q11EdgeS003G006082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1114427229050000000000) (24643299537582547019429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G006082F02AtanRatio = N3.frac (1114427229050000000000) (24643299537582547019429) := rfl
  have hInt35 : (24643299537582547019429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24643299537582547019429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1114427229050000000000 : Int) * 24643299537582547019429 = (1114427229050000000000 : Int) * 24643299537582547019429 := rfl
  have hBridge38 : ((q11EdgeS003G006082F02AtanReduced - ((q11EdgeS003G006082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G006082F02AtanReduced * ((q11EdgeS003G006082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G006082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G006082F02AtanDown_exact : rdn q11EdgeS003G006082F02AtanRatio = q11EdgeS003G006082F02AtanDown := by
  have hBridge1 : q11EdgeS003G006082F02AtanRatio = N3.frac (1114427229050000000000) (24643299537582547019429) := rfl
  have hInt2 : 0 < (24643299537582547019429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (49722468973 : Int) * 24643299537582547019429 ≤ (1114427229050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 869252492927919323583 rfl
  have hInt4 : (1114427229050000000000 : Int) * 1099511627776 < ((49722468973 : Int)+1) * 24643299537582547019429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23774047044654627695845 rfl
  have hBridge5 : (rdn q11EdgeS003G006082F02AtanRatio) = N3.frac (49722468973) 1099511627776 := root129_rdn_cert (49722468973 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G006082F02AtanDown = N3.frac (49722468973) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49722468973 : Int) * 1099511627776 = (49722468973 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G006082F02AtanRatio) = q11EdgeS003G006082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G006082F02AtanUp_exact : rup q11EdgeS003G006082F02AtanRatio = q11EdgeS003G006082F02AtanUp := by
  have hBridge1 : q11EdgeS003G006082F02AtanRatio = N3.frac (1114427229050000000000) (24643299537582547019429) := rfl
  have hInt2 : 0 < (24643299537582547019429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((49722468974 : Int)-1) * 24643299537582547019429 < (1114427229050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 869252492927919323582 rfl
  have hInt4 : (1114427229050000000000 : Int) * 1099511627776 ≤ (49722468974 : Int) * 24643299537582547019429 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23774047044654627695846 rfl
  have hBridge5 : (rup q11EdgeS003G006082F02AtanRatio) = N3.frac (49722468974) 1099511627776 := root129_rup_cert (49722468974 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G006082F02AtanUp = N3.frac (24861234487) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49722468974 : Int) * 549755813888 = (24861234487 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G006082F02AtanRatio) = q11EdgeS003G006082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G006082F02AtanH0 : Rat := ((8941403916934682386413247685091521924908582571634895656135073333696652667137695897809244415197884346179611055231563835327853 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G006082F02AtanH1 : Rat := ((2464042266175311319630970503564537143559786616290654451840858181654045325078924226074212952361250203 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G006082F02AtanH2 : Rat := ((1222639269856368429728834835923837420777424802486441600678806331747047008413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G006082F02AtanH3 : Rat := ((144458905246935392423839283914937052036159743005999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G006082F02AtanH4 : Rat := ((13275933100473982392695375 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G006082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G006082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G006082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G006082F02AtanP1 : Rat := ((2472323920770947674729 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G006082F02AtanP2 : Rat := ((6112385569216231155196132752530051985223441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G006082F02AtanP3 : Rat := ((15111797055748433378874979787678912113407641698710222106454122489 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G006082F02AtanP4 : Rat := ((37361257346762830146224838314823330034863396700410687774419538743518574916210695880481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G006082F02AtanP5 : Rat := ((92369130248481054013847337400549431575684242737692899397685300529996089211680070836631059402415806248064649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G006082F02AtanP6 : Rat := ((228366410254127019687053390059875637763108943247780898310800507005437615952994618809905773654504224455528023541245310903015555121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G006082F02AtanH6_exact : hsum (-q11EdgeS003G006082F02AtanDown ^ 2) 6 0 = q11EdgeS003G006082F02AtanH6 := by
  have hBridge1 : q11EdgeS003G006082F02AtanDown = N3.frac (49722468973) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49722468973 : Int) * (49722468973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2472323920770947674729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082F02AtanDown * q11EdgeS003G006082F02AtanDown) = N3.frac (2472323920770947674729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F02AtanDown ^ 2) = (q11EdgeS003G006082F02AtanDown * q11EdgeS003G006082F02AtanDown) := pow_two q11EdgeS003G006082F02AtanDown
  have hBridge8 : (q11EdgeS003G006082F02AtanDown ^ 2) = N3.frac (2472323920770947674729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082F02AtanDown ^ 2)) = N3.frac (-2472323920770947674729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2472323920770947674729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G006082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G006082F02AtanH5_exact : hsum (-q11EdgeS003G006082F02AtanDown ^ 2) 5 1 = q11EdgeS003G006082F02AtanH5 := by
  have hBridge1 : q11EdgeS003G006082F02AtanDown = N3.frac (49722468973) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49722468973 : Int) * (49722468973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2472323920770947674729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082F02AtanDown * q11EdgeS003G006082F02AtanDown) = N3.frac (2472323920770947674729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F02AtanDown ^ 2) = (q11EdgeS003G006082F02AtanDown * q11EdgeS003G006082F02AtanDown) := pow_two q11EdgeS003G006082F02AtanDown
  have hBridge8 : (q11EdgeS003G006082F02AtanDown ^ 2) = N3.frac (2472323920770947674729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082F02AtanDown ^ 2)) = N3.frac (-2472323920770947674729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2472323920770947674729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2472323920770947674729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G006082F02AtanDown ^ 2)) * q11EdgeS003G006082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G006082F02AtanDown ^ 2)) * q11EdgeS003G006082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G006082F02AtanDown ^ 2)) * q11EdgeS003G006082F02AtanH6)) = q11EdgeS003G006082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082F02AtanDown ^ 2) 5 0 q11EdgeS003G006082F02AtanH6 q11EdgeS003G006082F02AtanH5 q11EdgeS003G006082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d378689c21e9faa2 : q11EdgeS003G006082F02AtanH4 = N3.frac (13275933100473982392695375) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G006082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F02AtanH4_exact : hsum (-q11EdgeS003G006082F02AtanDown ^ 2) 4 2 = q11EdgeS003G006082F02AtanH4 := by
  have hBridge1 : q11EdgeS003G006082F02AtanDown = N3.frac (49722468973) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49722468973 : Int) * (49722468973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2472323920770947674729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082F02AtanDown * q11EdgeS003G006082F02AtanDown) = N3.frac (2472323920770947674729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F02AtanDown ^ 2) = (q11EdgeS003G006082F02AtanDown * q11EdgeS003G006082F02AtanDown) := pow_two q11EdgeS003G006082F02AtanDown
  have hBridge8 : (q11EdgeS003G006082F02AtanDown ^ 2) = N3.frac (2472323920770947674729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082F02AtanDown ^ 2)) = N3.frac (-2472323920770947674729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2472323920770947674729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082F02AtanH4 = N3.frac (13275933100473982392695375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d378689c21e9faa2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2472323920770947674729 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2472323920770947674729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G006082F02AtanDown ^ 2)) * q11EdgeS003G006082F02AtanH5) = N3.frac (-2472323920770947674729) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2472323920770947674729 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13275933100473982392695375 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G006082F02AtanDown ^ 2)) * q11EdgeS003G006082F02AtanH5)) = N3.frac (13275933100473982392695375) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13275933100473982392695375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13275933100473982392695375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G006082F02AtanDown ^ 2)) * q11EdgeS003G006082F02AtanH5)) = q11EdgeS003G006082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082F02AtanDown ^ 2) 4 1 q11EdgeS003G006082F02AtanH5 q11EdgeS003G006082F02AtanH4 q11EdgeS003G006082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2b2f622f8695ec06 : q11EdgeS003G006082F02AtanH3 = N3.frac (144458905246935392423839283914937052036159743005999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G006082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F02AtanH3_exact : hsum (-q11EdgeS003G006082F02AtanDown ^ 2) 3 3 = q11EdgeS003G006082F02AtanH3 := by
  have hBridge1 : q11EdgeS003G006082F02AtanDown = N3.frac (49722468973) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49722468973 : Int) * (49722468973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2472323920770947674729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082F02AtanDown * q11EdgeS003G006082F02AtanDown) = N3.frac (2472323920770947674729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F02AtanDown ^ 2) = (q11EdgeS003G006082F02AtanDown * q11EdgeS003G006082F02AtanDown) := pow_two q11EdgeS003G006082F02AtanDown
  have hBridge8 : (q11EdgeS003G006082F02AtanDown ^ 2) = N3.frac (2472323920770947674729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082F02AtanDown ^ 2)) = N3.frac (-2472323920770947674729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2472323920770947674729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082F02AtanH3 = N3.frac (144458905246935392423839283914937052036159743005999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2b2f622f8695ec06
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082F02AtanH4 = N3.frac (13275933100473982392695375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d378689c21e9faa2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2472323920770947674729 : Int) * (13275933100473982392695375 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-32822406974856639760787789139280987111082678375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G006082F02AtanDown ^ 2)) * q11EdgeS003G006082F02AtanH4) = N3.frac (-32822406974856639760787789139280987111082678375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-32822406974856639760787789139280987111082678375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144458905246935392423839283914937052036159743005999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G006082F02AtanDown ^ 2)) * q11EdgeS003G006082F02AtanH4)) = N3.frac (144458905246935392423839283914937052036159743005999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144458905246935392423839283914937052036159743005999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144458905246935392423839283914937052036159743005999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G006082F02AtanDown ^ 2)) * q11EdgeS003G006082F02AtanH4)) = q11EdgeS003G006082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082F02AtanDown ^ 2) 3 2 q11EdgeS003G006082F02AtanH4 q11EdgeS003G006082F02AtanH3 q11EdgeS003G006082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_056e7109b14ac085 : q11EdgeS003G006082F02AtanH2 = N3.frac (1222639269856368429728834835923837420777424802486441600678806331747047008413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G006082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F02AtanH2_exact : hsum (-q11EdgeS003G006082F02AtanDown ^ 2) 2 4 = q11EdgeS003G006082F02AtanH2 := by
  have hBridge1 : q11EdgeS003G006082F02AtanDown = N3.frac (49722468973) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49722468973 : Int) * (49722468973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2472323920770947674729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082F02AtanDown * q11EdgeS003G006082F02AtanDown) = N3.frac (2472323920770947674729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F02AtanDown ^ 2) = (q11EdgeS003G006082F02AtanDown * q11EdgeS003G006082F02AtanDown) := pow_two q11EdgeS003G006082F02AtanDown
  have hBridge8 : (q11EdgeS003G006082F02AtanDown ^ 2) = N3.frac (2472323920770947674729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082F02AtanDown ^ 2)) = N3.frac (-2472323920770947674729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2472323920770947674729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082F02AtanH2 = N3.frac (1222639269856368429728834835923837420777424802486441600678806331747047008413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_056e7109b14ac085
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082F02AtanH3 = N3.frac (144458905246935392423839283914937052036159743005999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2b2f622f8695ec06
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2472323920770947674729 : Int) * (144458905246935392423839283914937052036159743005999 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-357149207010382134478066418201022138204307609672467459893353149747699271 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G006082F02AtanDown ^ 2)) * q11EdgeS003G006082F02AtanH3) = N3.frac (-357149207010382134478066418201022138204307609672467459893353149747699271) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-357149207010382134478066418201022138204307609672467459893353149747699271 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222639269856368429728834835923837420777424802486441600678806331747047008413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G006082F02AtanDown ^ 2)) * q11EdgeS003G006082F02AtanH3)) = N3.frac (1222639269856368429728834835923837420777424802486441600678806331747047008413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222639269856368429728834835923837420777424802486441600678806331747047008413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222639269856368429728834835923837420777424802486441600678806331747047008413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G006082F02AtanDown ^ 2)) * q11EdgeS003G006082F02AtanH3)) = q11EdgeS003G006082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082F02AtanDown ^ 2) 2 3 q11EdgeS003G006082F02AtanH3 q11EdgeS003G006082F02AtanH2 q11EdgeS003G006082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_97f60118bf2d0dca : q11EdgeS003G006082F02AtanH1 = N3.frac (2464042266175311319630970503564537143559786616290654451840858181654045325078924226074212952361250203) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G006082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F02AtanH1_exact : hsum (-q11EdgeS003G006082F02AtanDown ^ 2) 1 5 = q11EdgeS003G006082F02AtanH1 := by
  have hBridge1 : q11EdgeS003G006082F02AtanDown = N3.frac (49722468973) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49722468973 : Int) * (49722468973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2472323920770947674729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082F02AtanDown * q11EdgeS003G006082F02AtanDown) = N3.frac (2472323920770947674729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F02AtanDown ^ 2) = (q11EdgeS003G006082F02AtanDown * q11EdgeS003G006082F02AtanDown) := pow_two q11EdgeS003G006082F02AtanDown
  have hBridge8 : (q11EdgeS003G006082F02AtanDown ^ 2) = N3.frac (2472323920770947674729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082F02AtanDown ^ 2)) = N3.frac (-2472323920770947674729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2472323920770947674729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082F02AtanH1 = N3.frac (2464042266175311319630970503564537143559786616290654451840858181654045325078924226074212952361250203) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_97f60118bf2d0dca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082F02AtanH2 = N3.frac (1222639269856368429728834835923837420777424802486441600678806331747047008413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_056e7109b14ac085
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2472323920770947674729 : Int) * (1222639269856368429728834835923837420777424802486441600678806331747047008413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-3022760313339825535279567061295548806337107031279497447974875380618458197715609202308258050495077 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G006082F02AtanDown ^ 2)) * q11EdgeS003G006082F02AtanH2) = N3.frac (-3022760313339825535279567061295548806337107031279497447974875380618458197715609202308258050495077) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-3022760313339825535279567061295548806337107031279497447974875380618458197715609202308258050495077 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464042266175311319630970503564537143559786616290654451840858181654045325078924226074212952361250203 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G006082F02AtanDown ^ 2)) * q11EdgeS003G006082F02AtanH2)) = N3.frac (2464042266175311319630970503564537143559786616290654451840858181654045325078924226074212952361250203) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464042266175311319630970503564537143559786616290654451840858181654045325078924226074212952361250203 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464042266175311319630970503564537143559786616290654451840858181654045325078924226074212952361250203 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G006082F02AtanDown ^ 2)) * q11EdgeS003G006082F02AtanH2)) = q11EdgeS003G006082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082F02AtanDown ^ 2) 1 4 q11EdgeS003G006082F02AtanH2 q11EdgeS003G006082F02AtanH1 q11EdgeS003G006082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d437999a8932a442 : q11EdgeS003G006082F02AtanH0 = N3.frac (8941403916934682386413247685091521924908582571634895656135073333696652667137695897809244415197884346179611055231563835327853) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G006082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F02AtanH0_exact : hsum (-q11EdgeS003G006082F02AtanDown ^ 2) 0 6 = q11EdgeS003G006082F02AtanH0 := by
  have hBridge1 : q11EdgeS003G006082F02AtanDown = N3.frac (49722468973) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49722468973 : Int) * (49722468973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2472323920770947674729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082F02AtanDown * q11EdgeS003G006082F02AtanDown) = N3.frac (2472323920770947674729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F02AtanDown ^ 2) = (q11EdgeS003G006082F02AtanDown * q11EdgeS003G006082F02AtanDown) := pow_two q11EdgeS003G006082F02AtanDown
  have hBridge8 : (q11EdgeS003G006082F02AtanDown ^ 2) = N3.frac (2472323920770947674729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082F02AtanDown ^ 2)) = N3.frac (-2472323920770947674729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2472323920770947674729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082F02AtanH0 = N3.frac (8941403916934682386413247685091521924908582571634895656135073333696652667137695897809244415197884346179611055231563835327853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d437999a8932a442
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082F02AtanH1 = N3.frac (2464042266175311319630970503564537143559786616290654451840858181654045325078924226074212952361250203) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_97f60118bf2d0dca
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2472323920770947674729 : Int) * (2464042266175311319630970503564537143559786616290654451840858181654045325078924226074212952361250203 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-6091910636455876744512245898914219643848000518363815823161336716691343150658841582476733917793239745793435654006229219987 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G006082F02AtanDown ^ 2)) * q11EdgeS003G006082F02AtanH1) = N3.frac (-6091910636455876744512245898914219643848000518363815823161336716691343150658841582476733917793239745793435654006229219987) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-6091910636455876744512245898914219643848000518363815823161336716691343150658841582476733917793239745793435654006229219987 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8941403916934682386413247685091521924908582571634895656135073333696652667137695897809244415197884346179611055231563835327853 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G006082F02AtanDown ^ 2)) * q11EdgeS003G006082F02AtanH1)) = N3.frac (8941403916934682386413247685091521924908582571634895656135073333696652667137695897809244415197884346179611055231563835327853) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8941403916934682386413247685091521924908582571634895656135073333696652667137695897809244415197884346179611055231563835327853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8941403916934682386413247685091521924908582571634895656135073333696652667137695897809244415197884346179611055231563835327853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G006082F02AtanDown ^ 2)) * q11EdgeS003G006082F02AtanH1)) = q11EdgeS003G006082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082F02AtanDown ^ 2) 0 5 q11EdgeS003G006082F02AtanH1 q11EdgeS003G006082F02AtanH0 q11EdgeS003G006082F02AtanH1_exact hBridge33
theorem q11EdgeS003G006082F02AtanP0_exact : (q11EdgeS003G006082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G006082F02AtanP0 := by
  have hBridge1 : q11EdgeS003G006082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G006082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_75924d5a9331731e : q11EdgeS003G006082F02AtanP1 = N3.frac (2472323920770947674729) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G006082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F02AtanP1_exact : (q11EdgeS003G006082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G006082F02AtanP1 := by
  have hBridge1 : q11EdgeS003G006082F02AtanP1 = N3.frac (2472323920770947674729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_75924d5a9331731e
  have hBridge2 : q11EdgeS003G006082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G006082F02AtanDown = N3.frac (49722468973) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49722468973 : Int) * (49722468973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2472323920770947674729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082F02AtanDown * q11EdgeS003G006082F02AtanDown) = N3.frac (2472323920770947674729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082F02AtanDown ^ 2) = (q11EdgeS003G006082F02AtanDown * q11EdgeS003G006082F02AtanDown) := pow_two q11EdgeS003G006082F02AtanDown
  have hBridge10 : (q11EdgeS003G006082F02AtanDown ^ 2) = N3.frac (2472323920770947674729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2472323920770947674729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2472323920770947674729 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082F02AtanP0 * (q11EdgeS003G006082F02AtanDown ^ 2)) = N3.frac (2472323920770947674729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2472323920770947674729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2472323920770947674729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082F02AtanP0 * (q11EdgeS003G006082F02AtanDown ^ 2)) = q11EdgeS003G006082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082F02AtanDown ^ 2) 0 q11EdgeS003G006082F02AtanP0 q11EdgeS003G006082F02AtanP1 q11EdgeS003G006082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f13f98443494d3b7 : q11EdgeS003G006082F02AtanP2 = N3.frac (6112385569216231155196132752530051985223441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G006082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F02AtanP2_exact : (q11EdgeS003G006082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G006082F02AtanP2 := by
  have hBridge1 : q11EdgeS003G006082F02AtanP2 = N3.frac (6112385569216231155196132752530051985223441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f13f98443494d3b7
  have hBridge2 : q11EdgeS003G006082F02AtanP1 = N3.frac (2472323920770947674729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_75924d5a9331731e
  have hBridge3 : q11EdgeS003G006082F02AtanDown = N3.frac (49722468973) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49722468973 : Int) * (49722468973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2472323920770947674729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082F02AtanDown * q11EdgeS003G006082F02AtanDown) = N3.frac (2472323920770947674729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082F02AtanDown ^ 2) = (q11EdgeS003G006082F02AtanDown * q11EdgeS003G006082F02AtanDown) := pow_two q11EdgeS003G006082F02AtanDown
  have hBridge10 : (q11EdgeS003G006082F02AtanDown ^ 2) = N3.frac (2472323920770947674729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2472323920770947674729 : Int) * (2472323920770947674729 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (6112385569216231155196132752530051985223441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082F02AtanP1 * (q11EdgeS003G006082F02AtanDown ^ 2)) = N3.frac (6112385569216231155196132752530051985223441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6112385569216231155196132752530051985223441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (6112385569216231155196132752530051985223441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082F02AtanP1 * (q11EdgeS003G006082F02AtanDown ^ 2)) = q11EdgeS003G006082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082F02AtanDown ^ 2) 1 q11EdgeS003G006082F02AtanP1 q11EdgeS003G006082F02AtanP2 q11EdgeS003G006082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_99ae07ff85f1174b : q11EdgeS003G006082F02AtanP3 = N3.frac (15111797055748433378874979787678912113407641698710222106454122489) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G006082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F02AtanP3_exact : (q11EdgeS003G006082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G006082F02AtanP3 := by
  have hBridge1 : q11EdgeS003G006082F02AtanP3 = N3.frac (15111797055748433378874979787678912113407641698710222106454122489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_99ae07ff85f1174b
  have hBridge2 : q11EdgeS003G006082F02AtanP2 = N3.frac (6112385569216231155196132752530051985223441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f13f98443494d3b7
  have hBridge3 : q11EdgeS003G006082F02AtanDown = N3.frac (49722468973) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49722468973 : Int) * (49722468973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2472323920770947674729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082F02AtanDown * q11EdgeS003G006082F02AtanDown) = N3.frac (2472323920770947674729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082F02AtanDown ^ 2) = (q11EdgeS003G006082F02AtanDown * q11EdgeS003G006082F02AtanDown) := pow_two q11EdgeS003G006082F02AtanDown
  have hBridge10 : (q11EdgeS003G006082F02AtanDown ^ 2) = N3.frac (2472323920770947674729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6112385569216231155196132752530051985223441 : Int) * (2472323920770947674729 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (15111797055748433378874979787678912113407641698710222106454122489 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082F02AtanP2 * (q11EdgeS003G006082F02AtanDown ^ 2)) = N3.frac (15111797055748433378874979787678912113407641698710222106454122489) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15111797055748433378874979787678912113407641698710222106454122489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (15111797055748433378874979787678912113407641698710222106454122489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082F02AtanP2 * (q11EdgeS003G006082F02AtanDown ^ 2)) = q11EdgeS003G006082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082F02AtanDown ^ 2) 2 q11EdgeS003G006082F02AtanP2 q11EdgeS003G006082F02AtanP3 q11EdgeS003G006082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_05720052e7c0ad47 : q11EdgeS003G006082F02AtanP4 = N3.frac (37361257346762830146224838314823330034863396700410687774419538743518574916210695880481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G006082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F02AtanP4_exact : (q11EdgeS003G006082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G006082F02AtanP4 := by
  have hBridge1 : q11EdgeS003G006082F02AtanP4 = N3.frac (37361257346762830146224838314823330034863396700410687774419538743518574916210695880481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_05720052e7c0ad47
  have hBridge2 : q11EdgeS003G006082F02AtanP3 = N3.frac (15111797055748433378874979787678912113407641698710222106454122489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_99ae07ff85f1174b
  have hBridge3 : q11EdgeS003G006082F02AtanDown = N3.frac (49722468973) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49722468973 : Int) * (49722468973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2472323920770947674729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082F02AtanDown * q11EdgeS003G006082F02AtanDown) = N3.frac (2472323920770947674729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082F02AtanDown ^ 2) = (q11EdgeS003G006082F02AtanDown * q11EdgeS003G006082F02AtanDown) := pow_two q11EdgeS003G006082F02AtanDown
  have hBridge10 : (q11EdgeS003G006082F02AtanDown ^ 2) = N3.frac (2472323920770947674729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15111797055748433378874979787678912113407641698710222106454122489 : Int) * (2472323920770947674729 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (37361257346762830146224838314823330034863396700410687774419538743518574916210695880481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082F02AtanP3 * (q11EdgeS003G006082F02AtanDown ^ 2)) = N3.frac (37361257346762830146224838314823330034863396700410687774419538743518574916210695880481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37361257346762830146224838314823330034863396700410687774419538743518574916210695880481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (37361257346762830146224838314823330034863396700410687774419538743518574916210695880481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082F02AtanP3 * (q11EdgeS003G006082F02AtanDown ^ 2)) = q11EdgeS003G006082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082F02AtanDown ^ 2) 3 q11EdgeS003G006082F02AtanP3 q11EdgeS003G006082F02AtanP4 q11EdgeS003G006082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2084707b87886a22 : q11EdgeS003G006082F02AtanP5 = N3.frac (92369130248481054013847337400549431575684242737692899397685300529996089211680070836631059402415806248064649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G006082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F02AtanP5_exact : (q11EdgeS003G006082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G006082F02AtanP5 := by
  have hBridge1 : q11EdgeS003G006082F02AtanP5 = N3.frac (92369130248481054013847337400549431575684242737692899397685300529996089211680070836631059402415806248064649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2084707b87886a22
  have hBridge2 : q11EdgeS003G006082F02AtanP4 = N3.frac (37361257346762830146224838314823330034863396700410687774419538743518574916210695880481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_05720052e7c0ad47
  have hBridge3 : q11EdgeS003G006082F02AtanDown = N3.frac (49722468973) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49722468973 : Int) * (49722468973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2472323920770947674729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082F02AtanDown * q11EdgeS003G006082F02AtanDown) = N3.frac (2472323920770947674729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082F02AtanDown ^ 2) = (q11EdgeS003G006082F02AtanDown * q11EdgeS003G006082F02AtanDown) := pow_two q11EdgeS003G006082F02AtanDown
  have hBridge10 : (q11EdgeS003G006082F02AtanDown ^ 2) = N3.frac (2472323920770947674729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37361257346762830146224838314823330034863396700410687774419538743518574916210695880481 : Int) * (2472323920770947674729 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (92369130248481054013847337400549431575684242737692899397685300529996089211680070836631059402415806248064649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082F02AtanP4 * (q11EdgeS003G006082F02AtanDown ^ 2)) = N3.frac (92369130248481054013847337400549431575684242737692899397685300529996089211680070836631059402415806248064649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (92369130248481054013847337400549431575684242737692899397685300529996089211680070836631059402415806248064649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (92369130248481054013847337400549431575684242737692899397685300529996089211680070836631059402415806248064649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082F02AtanP4 * (q11EdgeS003G006082F02AtanDown ^ 2)) = q11EdgeS003G006082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082F02AtanDown ^ 2) 4 q11EdgeS003G006082F02AtanP4 q11EdgeS003G006082F02AtanP5 q11EdgeS003G006082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d0e3c10c72709fe2 : q11EdgeS003G006082F02AtanP6 = N3.frac (228366410254127019687053390059875637763108943247780898310800507005437615952994618809905773654504224455528023541245310903015555121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G006082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F02AtanP6_exact : (q11EdgeS003G006082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G006082F02AtanP6 := by
  have hBridge1 : q11EdgeS003G006082F02AtanP6 = N3.frac (228366410254127019687053390059875637763108943247780898310800507005437615952994618809905773654504224455528023541245310903015555121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d0e3c10c72709fe2
  have hBridge2 : q11EdgeS003G006082F02AtanP5 = N3.frac (92369130248481054013847337400549431575684242737692899397685300529996089211680070836631059402415806248064649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2084707b87886a22
  have hBridge3 : q11EdgeS003G006082F02AtanDown = N3.frac (49722468973) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49722468973 : Int) * (49722468973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2472323920770947674729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082F02AtanDown * q11EdgeS003G006082F02AtanDown) = N3.frac (2472323920770947674729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082F02AtanDown ^ 2) = (q11EdgeS003G006082F02AtanDown * q11EdgeS003G006082F02AtanDown) := pow_two q11EdgeS003G006082F02AtanDown
  have hBridge10 : (q11EdgeS003G006082F02AtanDown ^ 2) = N3.frac (2472323920770947674729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (92369130248481054013847337400549431575684242737692899397685300529996089211680070836631059402415806248064649 : Int) * (2472323920770947674729 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (228366410254127019687053390059875637763108943247780898310800507005437615952994618809905773654504224455528023541245310903015555121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082F02AtanP5 * (q11EdgeS003G006082F02AtanDown ^ 2)) = N3.frac (228366410254127019687053390059875637763108943247780898310800507005437615952994618809905773654504224455528023541245310903015555121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (228366410254127019687053390059875637763108943247780898310800507005437615952994618809905773654504224455528023541245310903015555121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (228366410254127019687053390059875637763108943247780898310800507005437615952994618809905773654504224455528023541245310903015555121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082F02AtanP5 * (q11EdgeS003G006082F02AtanDown ^ 2)) = q11EdgeS003G006082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082F02AtanDown ^ 2) 5 q11EdgeS003G006082F02AtanP5 q11EdgeS003G006082F02AtanP6 q11EdgeS003G006082F02AtanP5_exact hBridge19
def q11EdgeS003G006082F02AtanSeries : QI := ⟨((6987171528373408162193700884606193456269276693410739958253892507575592856581183777619718308072986568284338129346298092713745714965793318367808891438914271511227 : Rat) / (45045 * 2 ^ 520)), ((6987171528514027404332431070638780589907283303986352327229603006836306303638173647762703790894668544962542093223447053584929860504892823529804225117771874368837 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G006082F02AtanShifted : QI := ⟨((6987171528373408162193700884606193456269276693410739958253892507575592856581183777619718308072986568284338129346298092713745714965793318367808891438914271511227 : Rat) / (45045 * 2 ^ 520)), ((6987171528514027404332431070638780589907283303986352327229603006836306303638173647762703790894668544962542093223447053584929860504892823529804225117771874368837 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G006082F02AtanPositive : QI := ⟨((4499004875070722825700777520154706953693868372326440542152553356225859751644622870504274599290063900943038831744228382294808869129069282402156605204481307264960316313372561807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4499004875073404924907926877235815913276510086695492776089921077440117972841225193777752486721438460704998970282801399642975619586941151361348895196860985865442369932012187249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS003G006082F02AtanValue : QI := ⟨((209677526349 : Rat) / 137438953472), ((838710105397 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_29697f5951a1f0ac : q11EdgeS003G006082F02AtanSeries.lo = N3.frac (6987171528373408162193700884606193456269276693410739958253892507575592856581183777619718308072986568284338129346298092713745714965793318367808891438914271511227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1adc7edde6b75cc6 : q11EdgeS003G006082F02AtanSeries.hi = N3.frac (6987171528514027404332431070638780589907283303986352327229603006836306303638173647762703790894668544962542093223447053584929860504892823529804225117771874368837) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F02AtanSeries_exact : atser q11EdgeS003G006082F02AtanRatio = q11EdgeS003G006082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G006082F02AtanRatio q11EdgeS003G006082F02AtanDown q11EdgeS003G006082F02AtanUp q11EdgeS003G006082F02AtanH0 q11EdgeS003G006082F02AtanP6 q11EdgeS003G006082F02AtanSeries
    q11EdgeS003G006082F02AtanDown_exact q11EdgeS003G006082F02AtanUp_exact q11EdgeS003G006082F02AtanH0_exact q11EdgeS003G006082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082F02AtanDown = N3.frac (49722468973) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G006082F02AtanUp = N3.frac (24861234487) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G006082F02AtanH0 = N3.frac (8941403916934682386413247685091521924908582571634895656135073333696652667137695897809244415197884346179611055231563835327853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d437999a8932a442
  have hBridge7 : q11EdgeS003G006082F02AtanP6 = N3.frac (228366410254127019687053390059875637763108943247780898310800507005437615952994618809905773654504224455528023541245310903015555121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d0e3c10c72709fe2
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (49722468973 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49722468973 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G006082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (49722468973 : Int) * (8941403916934682386413247685091521924908582571634895656135073333696652667137695897809244415197884346179611055231563835327853 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (444588678834845414226042304778127273576616232779524649146268660931811487635711780997529534107250334058158101778959222132358052075204969 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G006082F02AtanDown * q11EdgeS003G006082F02AtanH0) = N3.frac (444588678834845414226042304778127273576616232779524649146268660931811487635711780997529534107250334058158101778959222132358052075204969) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (49722468973 : Int) * (228366410254127019687053390059875637763108943247780898310800507005437615952994618809905773654504224455528023541245310903015555121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (11354941748336219781590472357046633010914771554656603567360846320370541001509864760211502015589647122187419968861583557156929551640293760733 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G006082F02AtanDown * q11EdgeS003G006082F02AtanP6) = N3.frac (11354941748336219781590472357046633010914771554656603567360846320370541001509864760211502015589647122187419968861583557156929551640293760733) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11354941748336219781590472357046633010914771554656603567360846320370541001509864760211502015589647122187419968861583557156929551640293760733 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (11354941748336219781590472357046633010914771554656603567360846320370541001509864760211502015589647122187419968861583557156929551640293760733 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G006082F02AtanDown * q11EdgeS003G006082F02AtanP6) / (13 : Rat)) = N3.frac (11354941748336219781590472357046633010914771554656603567360846320370541001509864760211502015589647122187419968861583557156929551640293760733) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((444588678834845414226042304778127273576616232779524649146268660931811487635711780997529534107250334058158101778959222132358052075204969 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (11354941748336219781590472357046633010914771554656603567360846320370541001509864760211502015589647122187419968861583557156929551640293760733 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6987171528373408162193700884606193456269276693410739958253892507575592856581183777619718308072986568284338129346298092713745714965793318367808891438914271511227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G006082F02AtanDown * q11EdgeS003G006082F02AtanH0) - ((q11EdgeS003G006082F02AtanDown * q11EdgeS003G006082F02AtanP6) / (13 : Rat))) = N3.frac (6987171528373408162193700884606193456269276693410739958253892507575592856581183777619718308072986568284338129346298092713745714965793318367808891438914271511227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((444588678834845414226042304778127273576616232779524649146268660931811487635711780997529534107250334058158101778959222132358052075204969 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (11354941748336219781590472357046633010914771554656603567360846320370541001509864760211502015589647122187419968861583557156929551640293760733 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6987171528373408240883447200576196542691250127743906723893259381345855578391848777787567448536349356550047097382552649472566099176567369465330684306150033390917 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G006082F02AtanDown * q11EdgeS003G006082F02AtanH0) + ((q11EdgeS003G006082F02AtanDown * q11EdgeS003G006082F02AtanP6) / (13 : Rat))) = N3.frac (6987171528373408240883447200576196542691250127743906723893259381345855578391848777787567448536349356550047097382552649472566099176567369465330684306150033390917) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((24861234487 : Int) * 1099511627776 - (49722468973 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G006082F02AtanUp - q11EdgeS003G006082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((6987171528373408240883447200576196542691250127743906723893259381345855578391848777787567448536349356550047097382552649472566099176567369465330684306150033390917 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6987171528514027404332431070638780589907283303986352327229603006836306303638173647762703790894668544962542093223447053584929860504892823529804225117771874368837 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G006082F02AtanDown * q11EdgeS003G006082F02AtanH0) + ((q11EdgeS003G006082F02AtanDown * q11EdgeS003G006082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G006082F02AtanUp - q11EdgeS003G006082F02AtanDown)) = N3.frac (6987171528514027404332431070638780589907283303986352327229603006836306303638173647762703790894668544962542093223447053584929860504892823529804225117771874368837) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G006082F02AtanSeries.lo = N3.frac (6987171528373408162193700884606193456269276693410739958253892507575592856581183777619718308072986568284338129346298092713745714965793318367808891438914271511227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_29697f5951a1f0ac
  have hBridge52 : q11EdgeS003G006082F02AtanSeries.hi = N3.frac (6987171528514027404332431070638780589907283303986352327229603006836306303638173647762703790894668544962542093223447053584929860504892823529804225117771874368837) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1adc7edde6b75cc6
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (6987171528373408162193700884606193456269276693410739958253892507575592856581183777619718308072986568284338129346298092713745714965793318367808891438914271511227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6987171528373408162193700884606193456269276693410739958253892507575592856581183777619718308072986568284338129346298092713745714965793318367808891438914271511227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G006082F02AtanDown * q11EdgeS003G006082F02AtanH0) - ((q11EdgeS003G006082F02AtanDown * q11EdgeS003G006082F02AtanP6) / (13 : Rat))) = q11EdgeS003G006082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (6987171528514027404332431070638780589907283303986352327229603006836306303638173647762703790894668544962542093223447053584929860504892823529804225117771874368837 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6987171528514027404332431070638780589907283303986352327229603006836306303638173647762703790894668544962542093223447053584929860504892823529804225117771874368837 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G006082F02AtanDown * q11EdgeS003G006082F02AtanH0) + ((q11EdgeS003G006082F02AtanDown * q11EdgeS003G006082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G006082F02AtanUp - q11EdgeS003G006082F02AtanDown)) = q11EdgeS003G006082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0dc9d1b9e8b4877e : q11EdgeS003G006082F02AtanShifted.lo = N3.frac (6987171528373408162193700884606193456269276693410739958253892507575592856581183777619718308072986568284338129346298092713745714965793318367808891438914271511227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f734a3fb805407a0 : q11EdgeS003G006082F02AtanShifted.hi = N3.frac (6987171528514027404332431070638780589907283303986352327229603006836306303638173647762703790894668544962542093223447053584929860504892823529804225117771874368837) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F02AtanShifted_exact : atanS q11EdgeS003G006082F02AtanReduced = q11EdgeS003G006082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G006082F02AtanReduced q11EdgeS003G006082F02AtanRatio q11EdgeS003G006082F02AtanIndex q11EdgeS003G006082F02AtanSeries q11EdgeS003G006082F02AtanShifted
    q11EdgeS003G006082F02AtanIndex_exact q11EdgeS003G006082F02AtanRatio_exact q11EdgeS003G006082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082F02AtanSeries.lo = N3.frac (6987171528373408162193700884606193456269276693410739958253892507575592856581183777619718308072986568284338129346298092713745714965793318367808891438914271511227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_29697f5951a1f0ac
  have hBridge5 : q11EdgeS003G006082F02AtanSeries.hi = N3.frac (6987171528514027404332431070638780589907283303986352327229603006836306303638173647762703790894668544962542093223447053584929860504892823529804225117771874368837) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1adc7edde6b75cc6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6987171528373408162193700884606193456269276693410739958253892507575592856581183777619718308072986568284338129346298092713745714965793318367808891438914271511227 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6987171528373408162193700884606193456269276693410739958253892507575592856581183777619718308072986568284338129346298092713745714965793318367808891438914271511227 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G006082F02AtanSeries.lo) = N3.frac (6987171528373408162193700884606193456269276693410739958253892507575592856581183777619718308072986568284338129346298092713745714965793318367808891438914271511227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6987171528514027404332431070638780589907283303986352327229603006836306303638173647762703790894668544962542093223447053584929860504892823529804225117771874368837 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6987171528514027404332431070638780589907283303986352327229603006836306303638173647762703790894668544962542093223447053584929860504892823529804225117771874368837 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G006082F02AtanSeries.hi) = N3.frac (6987171528514027404332431070638780589907283303986352327229603006836306303638173647762703790894668544962542093223447053584929860504892823529804225117771874368837) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G006082F02AtanShifted.lo = N3.frac (6987171528373408162193700884606193456269276693410739958253892507575592856581183777619718308072986568284338129346298092713745714965793318367808891438914271511227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0dc9d1b9e8b4877e
  have hBridge17 : q11EdgeS003G006082F02AtanShifted.hi = N3.frac (6987171528514027404332431070638780589907283303986352327229603006836306303638173647762703790894668544962542093223447053584929860504892823529804225117771874368837) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f734a3fb805407a0
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (6987171528373408162193700884606193456269276693410739958253892507575592856581183777619718308072986568284338129346298092713745714965793318367808891438914271511227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6987171528373408162193700884606193456269276693410739958253892507575592856581183777619718308072986568284338129346298092713745714965793318367808891438914271511227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G006082F02AtanSeries.lo) = q11EdgeS003G006082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (6987171528514027404332431070638780589907283303986352327229603006836306303638173647762703790894668544962542093223447053584929860504892823529804225117771874368837 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6987171528514027404332431070638780589907283303986352327229603006836306303638173647762703790894668544962542093223447053584929860504892823529804225117771874368837 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G006082F02AtanSeries.hi) = q11EdgeS003G006082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G006082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d746ae36cfa92a91 : q11EdgeS003G006082F02AtanPositive.lo = N3.frac (4499004875070722825700777520154706953693868372326440542152553356225859751644622870504274599290063900943038831744228382294808869129069282402156605204481307264960316313372561807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cedeec5788b9e8da : q11EdgeS003G006082F02AtanPositive.hi = N3.frac (4499004875073404924907926877235815913276510086695492776089921077440117972841225193777752486721438460704998970282801399642975619586941151361348895196860985865442369932012187249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F02AtanPositive_exact : atanP q11EdgeS003G006082F02AtanMagnitude = q11EdgeS003G006082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G006082F02AtanMagnitude q11EdgeS003G006082F02AtanReduced q11EdgeS003G006082F02AtanShifted q11EdgeS003G006082F02AtanPositive
    q11EdgeS003G006082F02AtanReduced_exact q11EdgeS003G006082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082F02AtanMagnitude = N3.frac (24643299537582547019429) (1114427229050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1114427229050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1114427229049999999999 rfl
  have hInt7 : (1 : Int) * 1114427229050000000000 < (24643299537582547019429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23528872308532547019428 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G006082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G006082F02AtanShifted.lo = N3.frac (6987171528373408162193700884606193456269276693410739958253892507575592856581183777619718308072986568284338129346298092713745714965793318367808891438914271511227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0dc9d1b9e8b4877e
  have hBridge24 : q11EdgeS003G006082F02AtanShifted.hi = N3.frac (6987171528514027404332431070638780589907283303986352327229603006836306303638173647762703790894668544962542093223447053584929860504892823529804225117771874368837) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f734a3fb805407a0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (6987171528514027404332431070638780589907283303986352327229603006836306303638173647762703790894668544962542093223447053584929860504892823529804225117771874368837 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4499004875070722825700777520154706953693868372326440542152553356225859751644622870504274599290063900943038831744228382294808869129069282402156605204481307264960316313372561807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G006082F02AtanShifted.hi) = N3.frac (4499004875070722825700777520154706953693868372326440542152553356225859751644622870504274599290063900943038831744228382294808869129069282402156605204481307264960316313372561807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (6987171528373408162193700884606193456269276693410739958253892507575592856581183777619718308072986568284338129346298092713745714965793318367808891438914271511227 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4499004875073404924907926877235815913276510086695492776089921077440117972841225193777752486721438460704998970282801399642975619586941151361348895196860985865442369932012187249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G006082F02AtanShifted.lo) = N3.frac (4499004875073404924907926877235815913276510086695492776089921077440117972841225193777752486721438460704998970282801399642975619586941151361348895196860985865442369932012187249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G006082F02AtanPositive.lo = N3.frac (4499004875070722825700777520154706953693868372326440542152553356225859751644622870504274599290063900943038831744228382294808869129069282402156605204481307264960316313372561807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d746ae36cfa92a91
  have hBridge46 : q11EdgeS003G006082F02AtanPositive.hi = N3.frac (4499004875073404924907926877235815913276510086695492776089921077440117972841225193777752486721438460704998970282801399642975619586941151361348895196860985865442369932012187249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cedeec5788b9e8da
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4499004875070722825700777520154706953693868372326440542152553356225859751644622870504274599290063900943038831744228382294808869129069282402156605204481307264960316313372561807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4499004875070722825700777520154706953693868372326440542152553356225859751644622870504274599290063900943038831744228382294808869129069282402156605204481307264960316313372561807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G006082F02AtanShifted.hi) = q11EdgeS003G006082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4499004875073404924907926877235815913276510086695492776089921077440117972841225193777752486721438460704998970282801399642975619586941151361348895196860985865442369932012187249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4499004875073404924907926877235815913276510086695492776089921077440117972841225193777752486721438460704998970282801399642975619586941151361348895196860985865442369932012187249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G006082F02AtanShifted.lo) = q11EdgeS003G006082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G006082F02AtanValue_exact : atanI q11EdgeS003G006082F02AtanArgument = q11EdgeS003G006082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G006082F02AtanArgument q11EdgeS003G006082F02AtanMagnitude q11EdgeS003G006082F02AtanPositive q11EdgeS003G006082F02AtanValue
    q11EdgeS003G006082F02AtanMagnitude_exact q11EdgeS003G006082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082F02AtanArgument = N3.frac (24643299537582547019429) (1114427229050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1114427229050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1114427229049999999999 rfl
  have hInt7 : (0 : Int) * 1114427229050000000000 ≤ (24643299537582547019429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24643299537582547019429 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G006082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G006082F02AtanPositive.lo = N3.frac (4499004875070722825700777520154706953693868372326440542152553356225859751644622870504274599290063900943038831744228382294808869129069282402156605204481307264960316313372561807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d746ae36cfa92a91
  have hBridge10 : q11EdgeS003G006082F02AtanPositive.hi = N3.frac (4499004875073404924907926877235815913276510086695492776089921077440117972841225193777752486721438460704998970282801399642975619586941151361348895196860985865442369932012187249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cedeec5788b9e8da
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1677420210792 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4499004875070722825700777520154706953693868372326440542152553356225859751644622870504274599290063900943038831744228382294808869129069282402156605204481307264960316313372561807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2489064106507710976014390219908226439925583612119445187902910864197594234756492208178357436345528599756906512597157897008895365613931019549587425103947904960112748749737951232 rfl
  have hInt13 : (4499004875070722825700777520154706953693868372326440542152553356225859751644622870504274599290063900943038831744228382294808869129069282402156605204481307264960316313372561807 : Int) * 1099511627776 < ((1677420210792 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 459933492145923234680492377963757636306389207160751880942586329320212702424479098315980589830878455420327301133360970963308460808257131052156245401320933439887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS003G006082F02AtanPositive.lo) = N3.frac (1677420210792) 1099511627776 := root129_rdn_cert (1677420210792 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1677420210794 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4499004875073404924907926877235815913276510086695492776089921077440117972841225193777752486721438460704998970282801399642975619586941151361348895196860985865442369932012187249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2489065772963585386321491831964427323809481327683580904026237718946274280540561720096353107197304553552560767581349754451783491352624556658258808438415419065878453218101428223 rfl
  have hInt17 : (4499004875073404924907926877235815913276510086695492776089921077440117972841225193777752486721438460704998970282801399642975619586941151361348895196860985865442369932012187249 : Int) * 1099511627776 ≤ (1677420210794 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 459931825690048824373390765907556752422491491596616164819259474571532656640409586397984918979102501624673046149169113520420335069563593943484862066853419334121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS003G006082F02AtanPositive.hi) = N3.frac (1677420210794) 1099511627776 := root129_rup_cert (1677420210794 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G006082F02AtanValue.lo = N3.frac (209677526349) (137438953472) := rfl
  have hBridge20 : q11EdgeS003G006082F02AtanValue.hi = N3.frac (838710105397) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1677420210792 : Int) * 137438953472 = (209677526349 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G006082F02AtanPositive.lo) = q11EdgeS003G006082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1677420210794 : Int) * 549755813888 = (838710105397 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G006082F02AtanPositive.hi) = q11EdgeS003G006082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G006082F02 : EV := ⟨⟨((879927685147 : Rat) / 274877906944), ((1759855370367 : Rat) / 549755813888)⟩, ⟨((1744551221953 : Rat) / 1099511627776), ((3489102443965 : Rat) / 2199023255552)⟩, ⟨((209677526349 : Rat) / 137438953472), ((838710105397 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G006082F02AtU_exact : edge q11EdgeS003G006082F02U q11EdgeS003G006082Y = q11EdgeS003G006082F02 := by
  refine q11Edge082_exact q11EdgeS003G006082F02U q11EdgeS003G006082Y q11EdgeS003G006082F02LogArgument q11EdgeS003G006082F02AtanArgument q11EdgeS003G006082F02LogValue q11EdgeS003G006082F02AtanValue q11EdgeS003G006082F02
    q11EdgeS003G006082F02LogArgument_exact q11EdgeS003G006082F02AtanArgument_exact q11EdgeS003G006082F02LogValue_exact q11EdgeS003G006082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082F02U = N3.frac (24643299537582547019429) (5047365536463761605000) := rfl
  have hBridge5 : q11EdgeS003G006082Y = N3.frac (222885445810000000) (1009473107292752321) := rfl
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
  have hInt17 : 0 < (5047365536463761605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5047365536463761604999 rfl
  have hInt18 : (0 : Int) * 5047365536463761605000 ≤ (24643299537582547019429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24643299537582547019429 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G006082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1009473107292752321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1009473107292752320 rfl
  have hInt22 : (0 : Int) * 1009473107292752321 ≤ (222885445810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 222885445810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G006082F02LogValue.lo = N3.frac (1744551221953) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G006082F02LogValue.hi = N3.frac (3489102443965) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1744551221953 : Int) * (1099511627776 : Int) = (1744551221953 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F02LogValue.lo) = N3.frac (1744551221953) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3489102443965 : Int) * (2199023255552 : Int) = (3489102443965 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F02LogValue.hi) = N3.frac (3489102443965) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G006082F02AtanValue.lo = N3.frac (209677526349) (137438953472) := rfl
  have hBridge37 : q11EdgeS003G006082F02AtanValue.hi = N3.frac (838710105397) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1744551221953 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (645039594177 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F02LogValue.lo) - (1 : Rat)) = N3.frac (645039594177) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5549637096977754005149560340480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24643299537582547019429 : Int) * (645039594177 : Int) * (5549637096977754005149560340480000 : Int) = (15895903932904497889050503094264933 : Int) * 5047365536463761605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G006082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F02LogValue.lo) - (1 : Rat))) = N3.frac (15895903932904497889050503094264933) (5549637096977754005149560340480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1083913495503467579130773504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (222885445810000000 : Int) * (209677526349 : Int) * (1083913495503467579130773504 : Int) = (365109913567460051935078125 : Int) * 1009473107292752321 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS003G006082Y * q11EdgeS003G006082F02AtanValue.lo) = N3.frac (365109913567460051935078125) (1083913495503467579130773504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5549637096977754005149560340480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1083913495503467579130773504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5549637096977754005149560340480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((15895903932904497889050503094264933 : Int) * 1083913495503467579130773504 + (365109913567460051935078125 : Int) * 5549637096977754005149560340480000) * (5549637096977754005149560340480000 : Int) = (17765266690369893354958103094264933 : Int) * 5549637096977754005149560340480000 * 1083913495503467579130773504 := rfl
  have hBridge57 : ((q11EdgeS003G006082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082F02AtanValue.lo)) = N3.frac (17765266690369893354958103094264933) (5549637096977754005149560340480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3489102443965 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1290079188413 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F02LogValue.hi) - (1 : Rat)) = N3.frac (1290079188413) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11099274193955508010299120680960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24643299537582547019429 : Int) * (1290079188413 : Int) * (11099274193955508010299120680960000 : Int) = (31791807867262950450818376462676177 : Int) * 5047365536463761605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G006082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F02LogValue.hi) - (1 : Rat))) = N3.frac (31791807867262950450818376462676177) (11099274193955508010299120680960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4335653982013870316523094016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (222885445810000000 : Int) * (838710105397 : Int) * (4335653982013870316523094016 : Int) = (1460439654271581500285703125 : Int) * 1009473107292752321 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G006082Y * q11EdgeS003G006082F02AtanValue.hi) = N3.frac (1460439654271581500285703125) (4335653982013870316523094016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11099274193955508010299120680960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4335653982013870316523094016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11099274193955508010299120680960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((31791807867262950450818376462676177 : Int) * 4335653982013870316523094016 + (1460439654271581500285703125 : Int) * 11099274193955508010299120680960000) * (11099274193955508010299120680960000 : Int) = (35530533382198199091549776462676177 : Int) * 11099274193955508010299120680960000 * 4335653982013870316523094016 := rfl
  have hBridge77 : ((q11EdgeS003G006082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082F02AtanValue.hi)) = N3.frac (35530533382198199091549776462676177) (11099274193955508010299120680960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5549637096977754005149560340480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3519710740588 : Int) * 5549637096977754005149560340480000 ≤ (17765266690369893354958103094264933 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5144700227667501763004617623339008 rfl
  have hInt80 : (17765266690369893354958103094264933 : Int) * 1099511627776 < ((3519710740588 : Int)+1) * 5549637096977754005149560340480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 404936869310252242144942717140991 rfl
  have hBridge81 : (rdn ((q11EdgeS003G006082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082F02AtanValue.lo))) = N3.frac (3519710740588) 1099511627776 := root129_rdn_cert (3519710740588 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11099274193955508010299120680960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3519710740734 : Int)-1) * 11099274193955508010299120680960000 < (35530533382198199091549776462676177 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4436014030386120125733712903012351 rfl
  have hInt84 : (35530533382198199091549776462676177 : Int) * 1099511627776 ≤ (3519710740734 : Int) * 11099274193955508010299120680960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6663260163569387884565407777947648 rfl
  have hBridge85 : (rup ((q11EdgeS003G006082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082F02AtanValue.hi))) = N3.frac (3519710740734) 1099511627776 := root129_rup_cert (3519710740734 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G006082F02.g.lo = N3.frac (879927685147) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3519710740588 : Int) * 274877906944 = (879927685147 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G006082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082F02AtanValue.lo))) = q11EdgeS003G006082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G006082F02.g.hi = N3.frac (1759855370367) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3519710740734 : Int) * 549755813888 = (1759855370367 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G006082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082F02AtanValue.hi))) = q11EdgeS003G006082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G006082F02.l.lo = N3.frac (1744551221953) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1744551221953 : Int) * 1099511627776 = (1744551221953 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F02LogValue.lo) = q11EdgeS003G006082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G006082F02.l.hi = N3.frac (3489102443965) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3489102443965 : Int) * 2199023255552 = (3489102443965 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F02LogValue.hi) = q11EdgeS003G006082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G006082F02.a.lo = N3.frac (209677526349) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (209677526349 : Int) * 137438953472 = (209677526349 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS003G006082F02AtanValue.lo = q11EdgeS003G006082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G006082F02.a.hi = N3.frac (838710105397) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (838710105397 : Int) * 549755813888 = (838710105397 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G006082F02AtanValue.hi = q11EdgeS003G006082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G006082F02_exact : edge (q11EdgeS003G006082X + frequencyEdge 2) q11EdgeS003G006082Y = q11EdgeS003G006082F02 := by
  rw [q11EdgeS003G006082F02U_exact]
  exact q11EdgeS003G006082F02AtU_exact

end Li2Lean.P0.Q11Data
end
