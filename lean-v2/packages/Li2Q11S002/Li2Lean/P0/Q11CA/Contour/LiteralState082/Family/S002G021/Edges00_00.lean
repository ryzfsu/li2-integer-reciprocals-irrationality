/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G021.Coordinates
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
def q11EdgeS002G021082P00U : Rat := ((10769823675553317832671 : Rat) / 5030425598317546645000)
def q11EdgeS002G021082P00LogArgument : Rat := ((116786876403194008418728309195801732754994241 : Rat) / 25305181700208447147234873291750756025000000)
def q11EdgeS002G021082P00AtanArgument : Rat := ((10769823675553317832671 : Rat) / 893182176650000000000)
theorem q11EdgeS002G021082P00U_exact : q11EdgeS002G021082X - pinnedEdge 0 = q11EdgeS002G021082P00U := by
  have hBridge1 : q11EdgeS002G021082X = N3.frac (12027430075132704493921) (5030425598317546645000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027430075132704493921 : Int) * 32 - (8 : Int) * 5030425598317546645000) * (5030425598317546645000 : Int) = (10769823675553317832671 : Int) * 5030425598317546645000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G021082X - pinnedEdge 0) = N3.frac (10769823675553317832671) (5030425598317546645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G021082P00U = N3.frac (10769823675553317832671) (5030425598317546645000) := rfl
  have hInt9 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10769823675553317832671 : Int) * 5030425598317546645000 = (10769823675553317832671 : Int) * 5030425598317546645000 := rfl
  have hBridge12 : (q11EdgeS002G021082X - pinnedEdge 0) = q11EdgeS002G021082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G021082P00LogArgument_exact : q11EdgeS002G021082P00U ^ 2 + q11EdgeS002G021082Y ^ 2 = q11EdgeS002G021082P00LogArgument := by
  have hBridge1 : q11EdgeS002G021082P00U = N3.frac (10769823675553317832671) (5030425598317546645000) := rfl
  have hInt2 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10769823675553317832671 : Int) * (10769823675553317832671 : Int) * (25305181700208447147234873291750756025000000 : Int) = (115989102002508776613505809195801732754994241 : Int) * 5030425598317546645000 * 5030425598317546645000 := rfl
  have hBridge6 : (q11EdgeS002G021082P00U * q11EdgeS002G021082P00U) = N3.frac (115989102002508776613505809195801732754994241) (25305181700208447147234873291750756025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P00U ^ 2) = (q11EdgeS002G021082P00U * q11EdgeS002G021082P00U) := pow_two q11EdgeS002G021082P00U
  have hBridge8 : (q11EdgeS002G021082P00U ^ 2) = N3.frac (115989102002508776613505809195801732754994241) (25305181700208447147234873291750756025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082Y = N3.frac (178636435330000000) (1006085119663509329) := rfl
  have hInt10 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1012207268008337885889394931670030241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (178636435330000000 : Int) * (178636435330000000 : Int) * (1012207268008337885889394931670030241 : Int) = (31910976027409272208900000000000000 : Int) * 1006085119663509329 * 1006085119663509329 := rfl
  have hBridge14 : (q11EdgeS002G021082Y * q11EdgeS002G021082Y) = N3.frac (31910976027409272208900000000000000) (1012207268008337885889394931670030241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G021082Y ^ 2) = (q11EdgeS002G021082Y * q11EdgeS002G021082Y) := pow_two q11EdgeS002G021082Y
  have hBridge16 : (q11EdgeS002G021082Y ^ 2) = N3.frac (31910976027409272208900000000000000) (1012207268008337885889394931670030241) := hBridge15.trans hBridge14
  have hInt17 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1012207268008337885889394931670030241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((115989102002508776613505809195801732754994241 : Int) * 1012207268008337885889394931670030241 + (31910976027409272208900000000000000 : Int) * 25305181700208447147234873291750756025000000) * (25305181700208447147234873291750756025000000 : Int) = (116786876403194008418728309195801732754994241 : Int) * 25305181700208447147234873291750756025000000 * 1012207268008337885889394931670030241 := rfl
  have hBridge21 : ((q11EdgeS002G021082P00U ^ 2) + (q11EdgeS002G021082Y ^ 2)) = N3.frac (116786876403194008418728309195801732754994241) (25305181700208447147234873291750756025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G021082P00LogArgument = N3.frac (116786876403194008418728309195801732754994241) (25305181700208447147234873291750756025000000) := rfl
  have hInt23 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116786876403194008418728309195801732754994241 : Int) * 25305181700208447147234873291750756025000000 = (116786876403194008418728309195801732754994241 : Int) * 25305181700208447147234873291750756025000000 := rfl
  have hBridge26 : ((q11EdgeS002G021082P00U ^ 2) + (q11EdgeS002G021082Y ^ 2)) = q11EdgeS002G021082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G021082P00AtanArgument_exact : q11EdgeS002G021082P00U / q11EdgeS002G021082Y = q11EdgeS002G021082P00AtanArgument := by
  have hBridge1 : q11EdgeS002G021082P00U = N3.frac (10769823675553317832671) (5030425598317546645000) := rfl
  have hBridge2 : q11EdgeS002G021082Y = N3.frac (178636435330000000) (1006085119663509329) := rfl
  have hInt3 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (178636435330000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10769823675553317832671 : Int) * 1006085119663509329 * (893182176650000000000 : Int) = (10769823675553317832671 : Int) * 5030425598317546645000 * (178636435330000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G021082P00U / q11EdgeS002G021082Y) = N3.frac (10769823675553317832671) (893182176650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G021082P00AtanArgument = N3.frac (10769823675553317832671) (893182176650000000000) := rfl
  have hInt10 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10769823675553317832671 : Int) * 893182176650000000000 = (10769823675553317832671 : Int) * 893182176650000000000 := rfl
  have hBridge13 : (q11EdgeS002G021082P00U / q11EdgeS002G021082Y) = q11EdgeS002G021082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G021082P00LogK : Int := 2
def q11EdgeS002G021082P00LogDown : Rat := ((634299577939 : Rat) / 549755813888)
def q11EdgeS002G021082P00LogUp : Rat := ((1268599155879 : Rat) / 1099511627776)
def q11EdgeS002G021082P00LogY : Rat := ((84543764051 : Rat) / 1184055391827)
theorem q11EdgeS002G021082P00LogK_exact : logRed q11EdgeS002G021082P00LogArgument = q11EdgeS002G021082P00LogK := by
  have hBridge1 : q11EdgeS002G021082P00LogArgument = N3.frac (116786876403194008418728309195801732754994241) (25305181700208447147234873291750756025000000) := rfl
  have hInt2 : (25305181700208447147234873291750756025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-4617145018850180949675753148605510803480639 : Int) * 116786876403194008418728309195801732754994241 + (21308756089573433228109104727886721352730608 : Int) * 25305181700208447147234873291750756025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G021082P00LogArgument.num = (116786876403194008418728309195801732754994241 : Int) ∧ q11EdgeS002G021082P00LogArgument.den = (25305181700208447147234873291750756025000000 : Nat) := N3.canonical hInt2 (-4617145018850180949675753148605510803480639) (21308756089573433228109104727886721352730608) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 116786876403194008418728309195801732754994241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (116786876403194008418728309195801732754994241 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 116786876403194008418728309195801732754994241 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25305181700208447147234873291750756025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25305181700208447147234873291750756025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25305181700208447147234873291750756025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (101220726800833788588939493167003024100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116786876403194008418728309195801732754994241 : Int) * 1 * (101220726800833788588939493167003024100000000 : Int) = (116786876403194008418728309195801732754994241 : Int) * 25305181700208447147234873291750756025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G021082P00LogArgument / pow2z (2 : Int)) = N3.frac (116786876403194008418728309195801732754994241) (101220726800833788588939493167003024100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (101220726800833788588939493167003024100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101220726800833788588939493167003024099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (116786876403194008418728309195801732754994241 : Int) * 3 ≤ (4 : Int) * 101220726800833788588939493167003024100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54522277993753129099573045080606898135017277 rfl
  have hBridge42 : (q11EdgeS002G021082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (101220726800833788588939493167003024100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101220726800833788588939493167003024099999999 rfl
  have hInt45 : (2 : Int) * 101220726800833788588939493167003024100000000 ≤ (116786876403194008418728309195801732754994241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 147919175607914448078305941253399150064982723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G021082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G021082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G021082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 116786876403194008418728309195801732754994241 : Int) - (Nat.log2 25305181700208447147234873291750756025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G021082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G021082P00LogDown_exact : rdn (q11EdgeS002G021082P00LogArgument / pow2z q11EdgeS002G021082P00LogK) = q11EdgeS002G021082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G021082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G021082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G021082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P00LogArgument = N3.frac (116786876403194008418728309195801732754994241) (25305181700208447147234873291750756025000000) := rfl
  have hInt10 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101220726800833788588939493167003024100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116786876403194008418728309195801732754994241 : Int) * 1 * (101220726800833788588939493167003024100000000 : Int) = (116786876403194008418728309195801732754994241 : Int) * 25305181700208447147234873291750756025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P00LogArgument / pow2z q11EdgeS002G021082P00LogK) = N3.frac (116786876403194008418728309195801732754994241) (101220726800833788588939493167003024100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101220726800833788588939493167003024100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1268599155878 : Int) * 101220726800833788588939493167003024100000000 ≤ (116786876403194008418728309195801732754994241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54972651496861288891007430471764255615638016 rfl
  have hInt18 : (116786876403194008418728309195801732754994241 : Int) * 1099511627776 < ((1268599155878 : Int)+1) * 101220726800833788588939493167003024100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46248075303972499697932062695238768484361983 rfl
  have hBridge19 : (rdn (q11EdgeS002G021082P00LogArgument / pow2z q11EdgeS002G021082P00LogK)) = N3.frac (1268599155878) 1099511627776 := root129_rdn_cert (1268599155878 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G021082P00LogDown = N3.frac (634299577939) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1268599155878 : Int) * 549755813888 = (634299577939 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G021082P00LogArgument / pow2z q11EdgeS002G021082P00LogK)) = q11EdgeS002G021082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G021082P00LogUp_exact : rup (q11EdgeS002G021082P00LogArgument / pow2z q11EdgeS002G021082P00LogK) = q11EdgeS002G021082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G021082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G021082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G021082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P00LogArgument = N3.frac (116786876403194008418728309195801732754994241) (25305181700208447147234873291750756025000000) := rfl
  have hInt10 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101220726800833788588939493167003024100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116786876403194008418728309195801732754994241 : Int) * 1 * (101220726800833788588939493167003024100000000 : Int) = (116786876403194008418728309195801732754994241 : Int) * 25305181700208447147234873291750756025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P00LogArgument / pow2z q11EdgeS002G021082P00LogK) = N3.frac (116786876403194008418728309195801732754994241) (101220726800833788588939493167003024100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101220726800833788588939493167003024100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1268599155879 : Int)-1) * 101220726800833788588939493167003024100000000 < (116786876403194008418728309195801732754994241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54972651496861288891007430471764255615638015 rfl
  have hInt18 : (116786876403194008418728309195801732754994241 : Int) * 1099511627776 ≤ (1268599155879 : Int) * 101220726800833788588939493167003024100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46248075303972499697932062695238768484361984 rfl
  have hBridge19 : (rup (q11EdgeS002G021082P00LogArgument / pow2z q11EdgeS002G021082P00LogK)) = N3.frac (1268599155879) 1099511627776 := root129_rup_cert (1268599155879 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G021082P00LogUp = N3.frac (1268599155879) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1268599155879 : Int) * 1099511627776 = (1268599155879 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G021082P00LogArgument / pow2z q11EdgeS002G021082P00LogK)) = q11EdgeS002G021082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G021082P00LogY_exact : logCoordinate q11EdgeS002G021082P00LogDown = q11EdgeS002G021082P00LogY := by
  have hBridge1 : q11EdgeS002G021082P00LogDown = N3.frac (634299577939) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((634299577939 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (84543764051 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G021082P00LogDown - (1 : Rat)) = N3.frac (84543764051) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((634299577939 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1184055391827 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G021082P00LogDown + (1 : Rat)) = N3.frac (1184055391827) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1184055391827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1184055391827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (84543764051 : Int) * 549755813888 * (1184055391827 : Int) = (84543764051 : Int) * 549755813888 * (1184055391827 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G021082P00LogDown - (1 : Rat)) / (q11EdgeS002G021082P00LogDown + (1 : Rat))) = N3.frac (84543764051) (1184055391827) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G021082P00LogDown = ((q11EdgeS002G021082P00LogDown - (1 : Rat)) / (q11EdgeS002G021082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G021082P00LogDown = N3.frac (84543764051) (1184055391827) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G021082P00LogY = N3.frac (84543764051) (1184055391827) := rfl
  have hInt23 : (1184055391827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1184055391827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (84543764051 : Int) * 1184055391827 = (84543764051 : Int) * 1184055391827 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G021082P00LogDown = q11EdgeS002G021082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G021082P00LogH0 : Rat := ((298416317532339482619623259483402792549030455341664462914253886443464158943692846063672832533114260255924620725485873400884 : Rat) / 297908494907889898452626293399170571628143678033874051363311205007035185290049613354040986478196017830388782740648002835695)
def q11EdgeS002G021082P00LogH1 : Rat := ((71047514037344238493683605195766267696012309525177529076607481759823026024412082539225449522721789 : Rat) / 212490171870508919319793738028842911416269593207346346766199115434309090229048621343567139670482455)
def q11EdgeS002G021082P00LogH2 : Rat := ((30423538758534275802659304442256647025835033361830780052077169032540031904 : Rat) / 151563563689309884388044404325565662225986717333164573834973274037132784895)
def q11EdgeS002G021082P00LogH3 : Rat := ((3101048626162527496981044407803263613930649253985 : Rat) / 21621248301500069089472877853917953855871946379451)
def q11EdgeS002G021082P00LogH4 : Rat := ((1720687523602188435750292 : Rat) / 15421858880060495482377219)
def q11EdgeS002G021082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G021082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G021082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G021082P00LogP1 : Rat := ((7147648039911159930601 : Rat) / 1401987170914590498397929)
def q11EdgeS002G021082P00LogP2 : Rat := ((51088872502445846504181439902010819136221201 : Rat) / 1965568027409097189952079804901632168715631489041)
def q11EdgeS002G021082P00LogP3 : Rat := ((365165279403378210993119368919314642793223571402385311268544871801 : Rat) / 2755701157987452443418989169555739313199758496966628615181332255220596089)
def q11EdgeS002G021082P00LogP4 : Rat := ((2610072893571167330419374765162503035258001588918792544123094123773233176903453601882401 : Rat) / 3863457670372889442178067964160780207568538058315388123021802098805619822346338569883038903099681)
def q11EdgeS002G021082P00LogP5 : Rat := ((18655882401759203712782765171659326283544679854187424242138449433528088069802320275550971756230030978123253001 : Rat) / 5416518089234361790047750789075828575057157782434073661151112818309730641637265697346199754149018506007068777102690960649)
def q11EdgeS002G021082P00LogP6 : Rat := ((133345681281747275082360583967460447737037280517194534567006125531771514149229050123457141104021765576136587328317378392615524983601 : Rat) / 7593888872133386331599433308644572010062183667608534347513662423619871469391595540018534277564331826748382678394548308752360867573764024482095921)
theorem q11EdgeS002G021082P00LogH6_exact : hsum (q11EdgeS002G021082P00LogY ^ 2) 6 0 = q11EdgeS002G021082P00LogH6 := by
  have hBridge1 : q11EdgeS002G021082P00LogY = N3.frac (84543764051) (1184055391827) := rfl
  have hInt2 : (1184055391827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1184055391827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1401987170914590498397929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (84543764051 : Int) * (84543764051 : Int) * (1401987170914590498397929 : Int) = (7147648039911159930601 : Int) * 1184055391827 * 1184055391827 := rfl
  have hBridge6 : (q11EdgeS002G021082P00LogY * q11EdgeS002G021082P00LogY) = N3.frac (7147648039911159930601) (1401987170914590498397929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P00LogY ^ 2) = (q11EdgeS002G021082P00LogY * q11EdgeS002G021082P00LogY) := pow_two q11EdgeS002G021082P00LogY
  have hBridge8 : (q11EdgeS002G021082P00LogY ^ 2) = N3.frac (7147648039911159930601) (1401987170914590498397929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G021082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G021082P00LogH5_exact : hsum (q11EdgeS002G021082P00LogY ^ 2) 5 1 = q11EdgeS002G021082P00LogH5 := by
  have hBridge1 : q11EdgeS002G021082P00LogY = N3.frac (84543764051) (1184055391827) := rfl
  have hInt2 : (1184055391827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1184055391827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1401987170914590498397929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (84543764051 : Int) * (84543764051 : Int) * (1401987170914590498397929 : Int) = (7147648039911159930601 : Int) * 1184055391827 * 1184055391827 := rfl
  have hBridge6 : (q11EdgeS002G021082P00LogY * q11EdgeS002G021082P00LogY) = N3.frac (7147648039911159930601) (1401987170914590498397929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P00LogY ^ 2) = (q11EdgeS002G021082P00LogY * q11EdgeS002G021082P00LogY) := pow_two q11EdgeS002G021082P00LogY
  have hBridge8 : (q11EdgeS002G021082P00LogY ^ 2) = N3.frac (7147648039911159930601) (1401987170914590498397929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1401987170914590498397929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7147648039911159930601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1401987170914590498397929 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G021082P00LogY ^ 2) * q11EdgeS002G021082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G021082P00LogY ^ 2) * q11EdgeS002G021082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G021082P00LogY ^ 2) * q11EdgeS002G021082P00LogH6)) = q11EdgeS002G021082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082P00LogY ^ 2) 5 0 q11EdgeS002G021082P00LogH6 q11EdgeS002G021082P00LogH5 q11EdgeS002G021082P00LogH6_exact hBridge32
theorem q11EdgeS002G021082P00LogH4_exact : hsum (q11EdgeS002G021082P00LogY ^ 2) 4 2 = q11EdgeS002G021082P00LogH4 := by
  have hBridge1 : q11EdgeS002G021082P00LogY = N3.frac (84543764051) (1184055391827) := rfl
  have hInt2 : (1184055391827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1184055391827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1401987170914590498397929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (84543764051 : Int) * (84543764051 : Int) * (1401987170914590498397929 : Int) = (7147648039911159930601 : Int) * 1184055391827 * 1184055391827 := rfl
  have hBridge6 : (q11EdgeS002G021082P00LogY * q11EdgeS002G021082P00LogY) = N3.frac (7147648039911159930601) (1401987170914590498397929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P00LogY ^ 2) = (q11EdgeS002G021082P00LogY * q11EdgeS002G021082P00LogY) := pow_two q11EdgeS002G021082P00LogY
  have hBridge8 : (q11EdgeS002G021082P00LogY ^ 2) = N3.frac (7147648039911159930601) (1401987170914590498397929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P00LogH4 = N3.frac (1720687523602188435750292) (15421858880060495482377219) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1401987170914590498397929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15421858880060495482377219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7147648039911159930601 : Int) * (1 : Int) * (15421858880060495482377219 : Int) = (7147648039911159930601 : Int) * 1401987170914590498397929 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G021082P00LogY ^ 2) * q11EdgeS002G021082P00LogH5) = N3.frac (7147648039911159930601) (15421858880060495482377219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15421858880060495482377219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15421858880060495482377219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15421858880060495482377219 + (7147648039911159930601 : Int) * 9) * (15421858880060495482377219 : Int) = (1720687523602188435750292 : Int) * 9 * 15421858880060495482377219 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G021082P00LogY ^ 2) * q11EdgeS002G021082P00LogH5)) = N3.frac (1720687523602188435750292) (15421858880060495482377219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15421858880060495482377219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15421858880060495482377219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1720687523602188435750292 : Int) * 15421858880060495482377219 = (1720687523602188435750292 : Int) * 15421858880060495482377219 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G021082P00LogY ^ 2) * q11EdgeS002G021082P00LogH5)) = q11EdgeS002G021082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082P00LogY ^ 2) 4 1 q11EdgeS002G021082P00LogH5 q11EdgeS002G021082P00LogH4 q11EdgeS002G021082P00LogH5_exact hBridge32
theorem q11EdgeS002G021082P00LogH3_exact : hsum (q11EdgeS002G021082P00LogY ^ 2) 3 3 = q11EdgeS002G021082P00LogH3 := by
  have hBridge1 : q11EdgeS002G021082P00LogY = N3.frac (84543764051) (1184055391827) := rfl
  have hInt2 : (1184055391827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1184055391827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1401987170914590498397929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (84543764051 : Int) * (84543764051 : Int) * (1401987170914590498397929 : Int) = (7147648039911159930601 : Int) * 1184055391827 * 1184055391827 := rfl
  have hBridge6 : (q11EdgeS002G021082P00LogY * q11EdgeS002G021082P00LogY) = N3.frac (7147648039911159930601) (1401987170914590498397929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P00LogY ^ 2) = (q11EdgeS002G021082P00LogY * q11EdgeS002G021082P00LogY) := pow_two q11EdgeS002G021082P00LogY
  have hBridge8 : (q11EdgeS002G021082P00LogY ^ 2) = N3.frac (7147648039911159930601) (1401987170914590498397929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P00LogH3 = N3.frac (3101048626162527496981044407803263613930649253985) (21621248301500069089472877853917953855871946379451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082P00LogH4 = N3.frac (1720687523602188435750292) (15421858880060495482377219) := rfl
  have hInt19 : (1401987170914590498397929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15421858880060495482377219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21621248301500069089472877853917953855871946379451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7147648039911159930601 : Int) * (1720687523602188435750292 : Int) * (21621248301500069089472877853917953855871946379451 : Int) = (12298868805374769913490428672127348806085485492 : Int) * 1401987170914590498397929 * 15421858880060495482377219 := rfl
  have hBridge23 : ((q11EdgeS002G021082P00LogY ^ 2) * q11EdgeS002G021082P00LogH4) = N3.frac (12298868805374769913490428672127348806085485492) (21621248301500069089472877853917953855871946379451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21621248301500069089472877853917953855871946379451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21621248301500069089472877853917953855871946379451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21621248301500069089472877853917953855871946379451 + (12298868805374769913490428672127348806085485492 : Int) * 7) * (21621248301500069089472877853917953855871946379451 : Int) = (3101048626162527496981044407803263613930649253985 : Int) * 7 * 21621248301500069089472877853917953855871946379451 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G021082P00LogY ^ 2) * q11EdgeS002G021082P00LogH4)) = N3.frac (3101048626162527496981044407803263613930649253985) (21621248301500069089472877853917953855871946379451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21621248301500069089472877853917953855871946379451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21621248301500069089472877853917953855871946379451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3101048626162527496981044407803263613930649253985 : Int) * 21621248301500069089472877853917953855871946379451 = (3101048626162527496981044407803263613930649253985 : Int) * 21621248301500069089472877853917953855871946379451 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G021082P00LogY ^ 2) * q11EdgeS002G021082P00LogH4)) = q11EdgeS002G021082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082P00LogY ^ 2) 3 2 q11EdgeS002G021082P00LogH4 q11EdgeS002G021082P00LogH3 q11EdgeS002G021082P00LogH4_exact hBridge32
theorem q11EdgeS002G021082P00LogH2_exact : hsum (q11EdgeS002G021082P00LogY ^ 2) 2 4 = q11EdgeS002G021082P00LogH2 := by
  have hBridge1 : q11EdgeS002G021082P00LogY = N3.frac (84543764051) (1184055391827) := rfl
  have hInt2 : (1184055391827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1184055391827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1401987170914590498397929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (84543764051 : Int) * (84543764051 : Int) * (1401987170914590498397929 : Int) = (7147648039911159930601 : Int) * 1184055391827 * 1184055391827 := rfl
  have hBridge6 : (q11EdgeS002G021082P00LogY * q11EdgeS002G021082P00LogY) = N3.frac (7147648039911159930601) (1401987170914590498397929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P00LogY ^ 2) = (q11EdgeS002G021082P00LogY * q11EdgeS002G021082P00LogY) := pow_two q11EdgeS002G021082P00LogY
  have hBridge8 : (q11EdgeS002G021082P00LogY ^ 2) = N3.frac (7147648039911159930601) (1401987170914590498397929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P00LogH2 = N3.frac (30423538758534275802659304442256647025835033361830780052077169032540031904) (151563563689309884388044404325565662225986717333164573834973274037132784895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082P00LogH3 = N3.frac (3101048626162527496981044407803263613930649253985) (21621248301500069089472877853917953855871946379451) := rfl
  have hInt19 : (1401987170914590498397929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21621248301500069089472877853917953855871946379451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30312712737861976877608880865113132445197343466632914766994654807426556979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7147648039911159930601 : Int) * (3101048626162527496981044407803263613930649253985 : Int) * (30312712737861976877608880865113132445197343466632914766994654807426556979 : Int) = (22165204134459785010084715428702916127537979039573057016502845022694985 : Int) * 1401987170914590498397929 * 21621248301500069089472877853917953855871946379451 := rfl
  have hBridge23 : ((q11EdgeS002G021082P00LogY ^ 2) * q11EdgeS002G021082P00LogH3) = N3.frac (22165204134459785010084715428702916127537979039573057016502845022694985) (30312712737861976877608880865113132445197343466632914766994654807426556979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30312712737861976877608880865113132445197343466632914766994654807426556979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (151563563689309884388044404325565662225986717333164573834973274037132784895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 30312712737861976877608880865113132445197343466632914766994654807426556979 + (22165204134459785010084715428702916127537979039573057016502845022694985 : Int) * 5) * (151563563689309884388044404325565662225986717333164573834973274037132784895 : Int) = (30423538758534275802659304442256647025835033361830780052077169032540031904 : Int) * 5 * 30312712737861976877608880865113132445197343466632914766994654807426556979 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G021082P00LogY ^ 2) * q11EdgeS002G021082P00LogH3)) = N3.frac (30423538758534275802659304442256647025835033361830780052077169032540031904) (151563563689309884388044404325565662225986717333164573834973274037132784895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (151563563689309884388044404325565662225986717333164573834973274037132784895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (151563563689309884388044404325565662225986717333164573834973274037132784895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30423538758534275802659304442256647025835033361830780052077169032540031904 : Int) * 151563563689309884388044404325565662225986717333164573834973274037132784895 = (30423538758534275802659304442256647025835033361830780052077169032540031904 : Int) * 151563563689309884388044404325565662225986717333164573834973274037132784895 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G021082P00LogY ^ 2) * q11EdgeS002G021082P00LogH3)) = q11EdgeS002G021082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082P00LogY ^ 2) 2 3 q11EdgeS002G021082P00LogH3 q11EdgeS002G021082P00LogH2 q11EdgeS002G021082P00LogH3_exact hBridge32
theorem q11EdgeS002G021082P00LogH1_exact : hsum (q11EdgeS002G021082P00LogY ^ 2) 1 5 = q11EdgeS002G021082P00LogH1 := by
  have hBridge1 : q11EdgeS002G021082P00LogY = N3.frac (84543764051) (1184055391827) := rfl
  have hInt2 : (1184055391827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1184055391827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1401987170914590498397929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (84543764051 : Int) * (84543764051 : Int) * (1401987170914590498397929 : Int) = (7147648039911159930601 : Int) * 1184055391827 * 1184055391827 := rfl
  have hBridge6 : (q11EdgeS002G021082P00LogY * q11EdgeS002G021082P00LogY) = N3.frac (7147648039911159930601) (1401987170914590498397929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P00LogY ^ 2) = (q11EdgeS002G021082P00LogY * q11EdgeS002G021082P00LogY) := pow_two q11EdgeS002G021082P00LogY
  have hBridge8 : (q11EdgeS002G021082P00LogY ^ 2) = N3.frac (7147648039911159930601) (1401987170914590498397929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P00LogH1 = N3.frac (71047514037344238493683605195766267696012309525177529076607481759823026024412082539225449522721789) (212490171870508919319793738028842911416269593207346346766199115434309090229048621343567139670482455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082P00LogH2 = N3.frac (30423538758534275802659304442256647025835033361830780052077169032540031904) (151563563689309884388044404325565662225986717333164573834973274037132784895) := rfl
  have hInt19 : (1401987170914590498397929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (151563563689309884388044404325565662225986717333164573834973274037132784895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (212490171870508919319793738028842911416269593207346346766199115434309090229048621343567139670482455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7147648039911159930601 : Int) * (30423538758534275802659304442256647025835033361830780052077169032540031904 : Int) * (212490171870508919319793738028842911416269593207346346766199115434309090229048621343567139670482455 : Int) = (217456747174598720419025852818630557255778456062080154541109948386662614729208758036402965894304 : Int) * 1401987170914590498397929 * 151563563689309884388044404325565662225986717333164573834973274037132784895 := rfl
  have hBridge23 : ((q11EdgeS002G021082P00LogY ^ 2) * q11EdgeS002G021082P00LogH2) = N3.frac (217456747174598720419025852818630557255778456062080154541109948386662614729208758036402965894304) (212490171870508919319793738028842911416269593207346346766199115434309090229048621343567139670482455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (212490171870508919319793738028842911416269593207346346766199115434309090229048621343567139670482455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (212490171870508919319793738028842911416269593207346346766199115434309090229048621343567139670482455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 212490171870508919319793738028842911416269593207346346766199115434309090229048621343567139670482455 + (217456747174598720419025852818630557255778456062080154541109948386662614729208758036402965894304 : Int) * 3) * (212490171870508919319793738028842911416269593207346346766199115434309090229048621343567139670482455 : Int) = (71047514037344238493683605195766267696012309525177529076607481759823026024412082539225449522721789 : Int) * 3 * 212490171870508919319793738028842911416269593207346346766199115434309090229048621343567139670482455 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G021082P00LogY ^ 2) * q11EdgeS002G021082P00LogH2)) = N3.frac (71047514037344238493683605195766267696012309525177529076607481759823026024412082539225449522721789) (212490171870508919319793738028842911416269593207346346766199115434309090229048621343567139670482455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (212490171870508919319793738028842911416269593207346346766199115434309090229048621343567139670482455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (212490171870508919319793738028842911416269593207346346766199115434309090229048621343567139670482455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (71047514037344238493683605195766267696012309525177529076607481759823026024412082539225449522721789 : Int) * 212490171870508919319793738028842911416269593207346346766199115434309090229048621343567139670482455 = (71047514037344238493683605195766267696012309525177529076607481759823026024412082539225449522721789 : Int) * 212490171870508919319793738028842911416269593207346346766199115434309090229048621343567139670482455 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G021082P00LogY ^ 2) * q11EdgeS002G021082P00LogH2)) = q11EdgeS002G021082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082P00LogY ^ 2) 1 4 q11EdgeS002G021082P00LogH2 q11EdgeS002G021082P00LogH1 q11EdgeS002G021082P00LogH2_exact hBridge32
theorem q11EdgeS002G021082P00LogH0_exact : hsum (q11EdgeS002G021082P00LogY ^ 2) 0 6 = q11EdgeS002G021082P00LogH0 := by
  have hBridge1 : q11EdgeS002G021082P00LogY = N3.frac (84543764051) (1184055391827) := rfl
  have hInt2 : (1184055391827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1184055391827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1401987170914590498397929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (84543764051 : Int) * (84543764051 : Int) * (1401987170914590498397929 : Int) = (7147648039911159930601 : Int) * 1184055391827 * 1184055391827 := rfl
  have hBridge6 : (q11EdgeS002G021082P00LogY * q11EdgeS002G021082P00LogY) = N3.frac (7147648039911159930601) (1401987170914590498397929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P00LogY ^ 2) = (q11EdgeS002G021082P00LogY * q11EdgeS002G021082P00LogY) := pow_two q11EdgeS002G021082P00LogY
  have hBridge8 : (q11EdgeS002G021082P00LogY ^ 2) = N3.frac (7147648039911159930601) (1401987170914590498397929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P00LogH0 = N3.frac (298416317532339482619623259483402792549030455341664462914253886443464158943692846063672832533114260255924620725485873400884) (297908494907889898452626293399170571628143678033874051363311205007035185290049613354040986478196017830388782740648002835695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082P00LogH1 = N3.frac (71047514037344238493683605195766267696012309525177529076607481759823026024412082539225449522721789) (212490171870508919319793738028842911416269593207346346766199115434309090229048621343567139670482455) := rfl
  have hInt19 : (1401987170914590498397929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (212490171870508919319793738028842911416269593207346346766199115434309090229048621343567139670482455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (297908494907889898452626293399170571628143678033874051363311205007035185290049613354040986478196017830388782740648002835695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7147648039911159930601 : Int) * (71047514037344238493683605195766267696012309525177529076607481759823026024412082539225449522721789 : Int) * (297908494907889898452626293399170571628143678033874051363311205007035185290049613354040986478196017830388782740648002835695 : Int) = (507822624449584166996966084232220920886777307790411550942681436428973653643232709631846054918242425535837984837870565189 : Int) * 1401987170914590498397929 * 212490171870508919319793738028842911416269593207346346766199115434309090229048621343567139670482455 := rfl
  have hBridge23 : ((q11EdgeS002G021082P00LogY ^ 2) * q11EdgeS002G021082P00LogH1) = N3.frac (507822624449584166996966084232220920886777307790411550942681436428973653643232709631846054918242425535837984837870565189) (297908494907889898452626293399170571628143678033874051363311205007035185290049613354040986478196017830388782740648002835695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (297908494907889898452626293399170571628143678033874051363311205007035185290049613354040986478196017830388782740648002835695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (297908494907889898452626293399170571628143678033874051363311205007035185290049613354040986478196017830388782740648002835695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 297908494907889898452626293399170571628143678033874051363311205007035185290049613354040986478196017830388782740648002835695 + (507822624449584166996966084232220920886777307790411550942681436428973653643232709631846054918242425535837984837870565189 : Int) * 1) * (297908494907889898452626293399170571628143678033874051363311205007035185290049613354040986478196017830388782740648002835695 : Int) = (298416317532339482619623259483402792549030455341664462914253886443464158943692846063672832533114260255924620725485873400884 : Int) * 1 * 297908494907889898452626293399170571628143678033874051363311205007035185290049613354040986478196017830388782740648002835695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G021082P00LogY ^ 2) * q11EdgeS002G021082P00LogH1)) = N3.frac (298416317532339482619623259483402792549030455341664462914253886443464158943692846063672832533114260255924620725485873400884) (297908494907889898452626293399170571628143678033874051363311205007035185290049613354040986478196017830388782740648002835695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (297908494907889898452626293399170571628143678033874051363311205007035185290049613354040986478196017830388782740648002835695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (297908494907889898452626293399170571628143678033874051363311205007035185290049613354040986478196017830388782740648002835695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (298416317532339482619623259483402792549030455341664462914253886443464158943692846063672832533114260255924620725485873400884 : Int) * 297908494907889898452626293399170571628143678033874051363311205007035185290049613354040986478196017830388782740648002835695 = (298416317532339482619623259483402792549030455341664462914253886443464158943692846063672832533114260255924620725485873400884 : Int) * 297908494907889898452626293399170571628143678033874051363311205007035185290049613354040986478196017830388782740648002835695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G021082P00LogY ^ 2) * q11EdgeS002G021082P00LogH1)) = q11EdgeS002G021082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082P00LogY ^ 2) 0 5 q11EdgeS002G021082P00LogH1 q11EdgeS002G021082P00LogH0 q11EdgeS002G021082P00LogH1_exact hBridge32
theorem q11EdgeS002G021082P00LogP0_exact : (q11EdgeS002G021082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G021082P00LogP0 := by
  have hBridge1 : q11EdgeS002G021082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G021082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G021082P00LogP1_exact : (q11EdgeS002G021082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G021082P00LogP1 := by
  have hBridge1 : q11EdgeS002G021082P00LogP1 = N3.frac (7147648039911159930601) (1401987170914590498397929) := rfl
  have hBridge2 : q11EdgeS002G021082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G021082P00LogY = N3.frac (84543764051) (1184055391827) := rfl
  have hInt4 : (1184055391827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1184055391827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1401987170914590498397929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (84543764051 : Int) * (84543764051 : Int) * (1401987170914590498397929 : Int) = (7147648039911159930601 : Int) * 1184055391827 * 1184055391827 := rfl
  have hBridge8 : (q11EdgeS002G021082P00LogY * q11EdgeS002G021082P00LogY) = N3.frac (7147648039911159930601) (1401987170914590498397929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P00LogY ^ 2) = (q11EdgeS002G021082P00LogY * q11EdgeS002G021082P00LogY) := pow_two q11EdgeS002G021082P00LogY
  have hBridge10 : (q11EdgeS002G021082P00LogY ^ 2) = N3.frac (7147648039911159930601) (1401987170914590498397929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1401987170914590498397929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1401987170914590498397929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7147648039911159930601 : Int) * (1401987170914590498397929 : Int) = (7147648039911159930601 : Int) * 1 * 1401987170914590498397929 := rfl
  have hBridge15 : (q11EdgeS002G021082P00LogP0 * (q11EdgeS002G021082P00LogY ^ 2)) = N3.frac (7147648039911159930601) (1401987170914590498397929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1401987170914590498397929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1401987170914590498397929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7147648039911159930601 : Int) * 1401987170914590498397929 = (7147648039911159930601 : Int) * 1401987170914590498397929 := rfl
  have hBridge19 : (q11EdgeS002G021082P00LogP0 * (q11EdgeS002G021082P00LogY ^ 2)) = q11EdgeS002G021082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P00LogY ^ 2) 0 q11EdgeS002G021082P00LogP0 q11EdgeS002G021082P00LogP1 q11EdgeS002G021082P00LogP0_exact hBridge19
theorem q11EdgeS002G021082P00LogP2_exact : (q11EdgeS002G021082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G021082P00LogP2 := by
  have hBridge1 : q11EdgeS002G021082P00LogP2 = N3.frac (51088872502445846504181439902010819136221201) (1965568027409097189952079804901632168715631489041) := rfl
  have hBridge2 : q11EdgeS002G021082P00LogP1 = N3.frac (7147648039911159930601) (1401987170914590498397929) := rfl
  have hBridge3 : q11EdgeS002G021082P00LogY = N3.frac (84543764051) (1184055391827) := rfl
  have hInt4 : (1184055391827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1184055391827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1401987170914590498397929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (84543764051 : Int) * (84543764051 : Int) * (1401987170914590498397929 : Int) = (7147648039911159930601 : Int) * 1184055391827 * 1184055391827 := rfl
  have hBridge8 : (q11EdgeS002G021082P00LogY * q11EdgeS002G021082P00LogY) = N3.frac (7147648039911159930601) (1401987170914590498397929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P00LogY ^ 2) = (q11EdgeS002G021082P00LogY * q11EdgeS002G021082P00LogY) := pow_two q11EdgeS002G021082P00LogY
  have hBridge10 : (q11EdgeS002G021082P00LogY ^ 2) = N3.frac (7147648039911159930601) (1401987170914590498397929) := hBridge9.trans hBridge8
  have hInt11 : (1401987170914590498397929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1401987170914590498397929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1965568027409097189952079804901632168715631489041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7147648039911159930601 : Int) * (7147648039911159930601 : Int) * (1965568027409097189952079804901632168715631489041 : Int) = (51088872502445846504181439902010819136221201 : Int) * 1401987170914590498397929 * 1401987170914590498397929 := rfl
  have hBridge15 : (q11EdgeS002G021082P00LogP1 * (q11EdgeS002G021082P00LogY ^ 2)) = N3.frac (51088872502445846504181439902010819136221201) (1965568027409097189952079804901632168715631489041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1965568027409097189952079804901632168715631489041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1965568027409097189952079804901632168715631489041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51088872502445846504181439902010819136221201 : Int) * 1965568027409097189952079804901632168715631489041 = (51088872502445846504181439902010819136221201 : Int) * 1965568027409097189952079804901632168715631489041 := rfl
  have hBridge19 : (q11EdgeS002G021082P00LogP1 * (q11EdgeS002G021082P00LogY ^ 2)) = q11EdgeS002G021082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P00LogY ^ 2) 1 q11EdgeS002G021082P00LogP1 q11EdgeS002G021082P00LogP2 q11EdgeS002G021082P00LogP1_exact hBridge19
theorem q11EdgeS002G021082P00LogP3_exact : (q11EdgeS002G021082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G021082P00LogP3 := by
  have hBridge1 : q11EdgeS002G021082P00LogP3 = N3.frac (365165279403378210993119368919314642793223571402385311268544871801) (2755701157987452443418989169555739313199758496966628615181332255220596089) := rfl
  have hBridge2 : q11EdgeS002G021082P00LogP2 = N3.frac (51088872502445846504181439902010819136221201) (1965568027409097189952079804901632168715631489041) := rfl
  have hBridge3 : q11EdgeS002G021082P00LogY = N3.frac (84543764051) (1184055391827) := rfl
  have hInt4 : (1184055391827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1184055391827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1401987170914590498397929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (84543764051 : Int) * (84543764051 : Int) * (1401987170914590498397929 : Int) = (7147648039911159930601 : Int) * 1184055391827 * 1184055391827 := rfl
  have hBridge8 : (q11EdgeS002G021082P00LogY * q11EdgeS002G021082P00LogY) = N3.frac (7147648039911159930601) (1401987170914590498397929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P00LogY ^ 2) = (q11EdgeS002G021082P00LogY * q11EdgeS002G021082P00LogY) := pow_two q11EdgeS002G021082P00LogY
  have hBridge10 : (q11EdgeS002G021082P00LogY ^ 2) = N3.frac (7147648039911159930601) (1401987170914590498397929) := hBridge9.trans hBridge8
  have hInt11 : (1965568027409097189952079804901632168715631489041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1401987170914590498397929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2755701157987452443418989169555739313199758496966628615181332255220596089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51088872502445846504181439902010819136221201 : Int) * (7147648039911159930601 : Int) * (2755701157987452443418989169555739313199758496966628615181332255220596089 : Int) = (365165279403378210993119368919314642793223571402385311268544871801 : Int) * 1965568027409097189952079804901632168715631489041 * 1401987170914590498397929 := rfl
  have hBridge15 : (q11EdgeS002G021082P00LogP2 * (q11EdgeS002G021082P00LogY ^ 2)) = N3.frac (365165279403378210993119368919314642793223571402385311268544871801) (2755701157987452443418989169555739313199758496966628615181332255220596089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2755701157987452443418989169555739313199758496966628615181332255220596089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2755701157987452443418989169555739313199758496966628615181332255220596089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (365165279403378210993119368919314642793223571402385311268544871801 : Int) * 2755701157987452443418989169555739313199758496966628615181332255220596089 = (365165279403378210993119368919314642793223571402385311268544871801 : Int) * 2755701157987452443418989169555739313199758496966628615181332255220596089 := rfl
  have hBridge19 : (q11EdgeS002G021082P00LogP2 * (q11EdgeS002G021082P00LogY ^ 2)) = q11EdgeS002G021082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P00LogY ^ 2) 2 q11EdgeS002G021082P00LogP2 q11EdgeS002G021082P00LogP3 q11EdgeS002G021082P00LogP2_exact hBridge19
theorem q11EdgeS002G021082P00LogP4_exact : (q11EdgeS002G021082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G021082P00LogP4 := by
  have hBridge1 : q11EdgeS002G021082P00LogP4 = N3.frac (2610072893571167330419374765162503035258001588918792544123094123773233176903453601882401) (3863457670372889442178067964160780207568538058315388123021802098805619822346338569883038903099681) := rfl
  have hBridge2 : q11EdgeS002G021082P00LogP3 = N3.frac (365165279403378210993119368919314642793223571402385311268544871801) (2755701157987452443418989169555739313199758496966628615181332255220596089) := rfl
  have hBridge3 : q11EdgeS002G021082P00LogY = N3.frac (84543764051) (1184055391827) := rfl
  have hInt4 : (1184055391827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1184055391827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1401987170914590498397929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (84543764051 : Int) * (84543764051 : Int) * (1401987170914590498397929 : Int) = (7147648039911159930601 : Int) * 1184055391827 * 1184055391827 := rfl
  have hBridge8 : (q11EdgeS002G021082P00LogY * q11EdgeS002G021082P00LogY) = N3.frac (7147648039911159930601) (1401987170914590498397929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P00LogY ^ 2) = (q11EdgeS002G021082P00LogY * q11EdgeS002G021082P00LogY) := pow_two q11EdgeS002G021082P00LogY
  have hBridge10 : (q11EdgeS002G021082P00LogY ^ 2) = N3.frac (7147648039911159930601) (1401987170914590498397929) := hBridge9.trans hBridge8
  have hInt11 : (2755701157987452443418989169555739313199758496966628615181332255220596089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1401987170914590498397929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3863457670372889442178067964160780207568538058315388123021802098805619822346338569883038903099681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (365165279403378210993119368919314642793223571402385311268544871801 : Int) * (7147648039911159930601 : Int) * (3863457670372889442178067964160780207568538058315388123021802098805619822346338569883038903099681 : Int) = (2610072893571167330419374765162503035258001588918792544123094123773233176903453601882401 : Int) * 2755701157987452443418989169555739313199758496966628615181332255220596089 * 1401987170914590498397929 := rfl
  have hBridge15 : (q11EdgeS002G021082P00LogP3 * (q11EdgeS002G021082P00LogY ^ 2)) = N3.frac (2610072893571167330419374765162503035258001588918792544123094123773233176903453601882401) (3863457670372889442178067964160780207568538058315388123021802098805619822346338569883038903099681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3863457670372889442178067964160780207568538058315388123021802098805619822346338569883038903099681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3863457670372889442178067964160780207568538058315388123021802098805619822346338569883038903099681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2610072893571167330419374765162503035258001588918792544123094123773233176903453601882401 : Int) * 3863457670372889442178067964160780207568538058315388123021802098805619822346338569883038903099681 = (2610072893571167330419374765162503035258001588918792544123094123773233176903453601882401 : Int) * 3863457670372889442178067964160780207568538058315388123021802098805619822346338569883038903099681 := rfl
  have hBridge19 : (q11EdgeS002G021082P00LogP3 * (q11EdgeS002G021082P00LogY ^ 2)) = q11EdgeS002G021082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P00LogY ^ 2) 3 q11EdgeS002G021082P00LogP3 q11EdgeS002G021082P00LogP4 q11EdgeS002G021082P00LogP3_exact hBridge19
theorem q11EdgeS002G021082P00LogP5_exact : (q11EdgeS002G021082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G021082P00LogP5 := by
  have hBridge1 : q11EdgeS002G021082P00LogP5 = N3.frac (18655882401759203712782765171659326283544679854187424242138449433528088069802320275550971756230030978123253001) (5416518089234361790047750789075828575057157782434073661151112818309730641637265697346199754149018506007068777102690960649) := rfl
  have hBridge2 : q11EdgeS002G021082P00LogP4 = N3.frac (2610072893571167330419374765162503035258001588918792544123094123773233176903453601882401) (3863457670372889442178067964160780207568538058315388123021802098805619822346338569883038903099681) := rfl
  have hBridge3 : q11EdgeS002G021082P00LogY = N3.frac (84543764051) (1184055391827) := rfl
  have hInt4 : (1184055391827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1184055391827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1401987170914590498397929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (84543764051 : Int) * (84543764051 : Int) * (1401987170914590498397929 : Int) = (7147648039911159930601 : Int) * 1184055391827 * 1184055391827 := rfl
  have hBridge8 : (q11EdgeS002G021082P00LogY * q11EdgeS002G021082P00LogY) = N3.frac (7147648039911159930601) (1401987170914590498397929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P00LogY ^ 2) = (q11EdgeS002G021082P00LogY * q11EdgeS002G021082P00LogY) := pow_two q11EdgeS002G021082P00LogY
  have hBridge10 : (q11EdgeS002G021082P00LogY ^ 2) = N3.frac (7147648039911159930601) (1401987170914590498397929) := hBridge9.trans hBridge8
  have hInt11 : (3863457670372889442178067964160780207568538058315388123021802098805619822346338569883038903099681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1401987170914590498397929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5416518089234361790047750789075828575057157782434073661151112818309730641637265697346199754149018506007068777102690960649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2610072893571167330419374765162503035258001588918792544123094123773233176903453601882401 : Int) * (7147648039911159930601 : Int) * (5416518089234361790047750789075828575057157782434073661151112818309730641637265697346199754149018506007068777102690960649 : Int) = (18655882401759203712782765171659326283544679854187424242138449433528088069802320275550971756230030978123253001 : Int) * 3863457670372889442178067964160780207568538058315388123021802098805619822346338569883038903099681 * 1401987170914590498397929 := rfl
  have hBridge15 : (q11EdgeS002G021082P00LogP4 * (q11EdgeS002G021082P00LogY ^ 2)) = N3.frac (18655882401759203712782765171659326283544679854187424242138449433528088069802320275550971756230030978123253001) (5416518089234361790047750789075828575057157782434073661151112818309730641637265697346199754149018506007068777102690960649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5416518089234361790047750789075828575057157782434073661151112818309730641637265697346199754149018506007068777102690960649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5416518089234361790047750789075828575057157782434073661151112818309730641637265697346199754149018506007068777102690960649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18655882401759203712782765171659326283544679854187424242138449433528088069802320275550971756230030978123253001 : Int) * 5416518089234361790047750789075828575057157782434073661151112818309730641637265697346199754149018506007068777102690960649 = (18655882401759203712782765171659326283544679854187424242138449433528088069802320275550971756230030978123253001 : Int) * 5416518089234361790047750789075828575057157782434073661151112818309730641637265697346199754149018506007068777102690960649 := rfl
  have hBridge19 : (q11EdgeS002G021082P00LogP4 * (q11EdgeS002G021082P00LogY ^ 2)) = q11EdgeS002G021082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P00LogY ^ 2) 4 q11EdgeS002G021082P00LogP4 q11EdgeS002G021082P00LogP5 q11EdgeS002G021082P00LogP4_exact hBridge19
theorem q11EdgeS002G021082P00LogP6_exact : (q11EdgeS002G021082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G021082P00LogP6 := by
  have hBridge1 : q11EdgeS002G021082P00LogP6 = N3.frac (133345681281747275082360583967460447737037280517194534567006125531771514149229050123457141104021765576136587328317378392615524983601) (7593888872133386331599433308644572010062183667608534347513662423619871469391595540018534277564331826748382678394548308752360867573764024482095921) := rfl
  have hBridge2 : q11EdgeS002G021082P00LogP5 = N3.frac (18655882401759203712782765171659326283544679854187424242138449433528088069802320275550971756230030978123253001) (5416518089234361790047750789075828575057157782434073661151112818309730641637265697346199754149018506007068777102690960649) := rfl
  have hBridge3 : q11EdgeS002G021082P00LogY = N3.frac (84543764051) (1184055391827) := rfl
  have hInt4 : (1184055391827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1184055391827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1401987170914590498397929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (84543764051 : Int) * (84543764051 : Int) * (1401987170914590498397929 : Int) = (7147648039911159930601 : Int) * 1184055391827 * 1184055391827 := rfl
  have hBridge8 : (q11EdgeS002G021082P00LogY * q11EdgeS002G021082P00LogY) = N3.frac (7147648039911159930601) (1401987170914590498397929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P00LogY ^ 2) = (q11EdgeS002G021082P00LogY * q11EdgeS002G021082P00LogY) := pow_two q11EdgeS002G021082P00LogY
  have hBridge10 : (q11EdgeS002G021082P00LogY ^ 2) = N3.frac (7147648039911159930601) (1401987170914590498397929) := hBridge9.trans hBridge8
  have hInt11 : (5416518089234361790047750789075828575057157782434073661151112818309730641637265697346199754149018506007068777102690960649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1401987170914590498397929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7593888872133386331599433308644572010062183667608534347513662423619871469391595540018534277564331826748382678394548308752360867573764024482095921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18655882401759203712782765171659326283544679854187424242138449433528088069802320275550971756230030978123253001 : Int) * (7147648039911159930601 : Int) * (7593888872133386331599433308644572010062183667608534347513662423619871469391595540018534277564331826748382678394548308752360867573764024482095921 : Int) = (133345681281747275082360583967460447737037280517194534567006125531771514149229050123457141104021765576136587328317378392615524983601 : Int) * 5416518089234361790047750789075828575057157782434073661151112818309730641637265697346199754149018506007068777102690960649 * 1401987170914590498397929 := rfl
  have hBridge15 : (q11EdgeS002G021082P00LogP5 * (q11EdgeS002G021082P00LogY ^ 2)) = N3.frac (133345681281747275082360583967460447737037280517194534567006125531771514149229050123457141104021765576136587328317378392615524983601) (7593888872133386331599433308644572010062183667608534347513662423619871469391595540018534277564331826748382678394548308752360867573764024482095921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7593888872133386331599433308644572010062183667608534347513662423619871469391595540018534277564331826748382678394548308752360867573764024482095921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7593888872133386331599433308644572010062183667608534347513662423619871469391595540018534277564331826748382678394548308752360867573764024482095921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (133345681281747275082360583967460447737037280517194534567006125531771514149229050123457141104021765576136587328317378392615524983601 : Int) * 7593888872133386331599433308644572010062183667608534347513662423619871469391595540018534277564331826748382678394548308752360867573764024482095921 = (133345681281747275082360583967460447737037280517194534567006125531771514149229050123457141104021765576136587328317378392615524983601 : Int) * 7593888872133386331599433308644572010062183667608534347513662423619871469391595540018534277564331826748382678394548308752360867573764024482095921 := rfl
  have hBridge19 : (q11EdgeS002G021082P00LogP5 * (q11EdgeS002G021082P00LogY ^ 2)) = q11EdgeS002G021082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P00LogY ^ 2) 5 q11EdgeS002G021082P00LogP5 q11EdgeS002G021082P00LogP6 q11EdgeS002G021082P00LogP5_exact hBridge19
def q11EdgeS002G021082P00LogPositive : QI := ⟨((1681528783499 : Rat) / 1099511627776), ((1681528783501 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G021082P00LogPositive_exact : logPos q11EdgeS002G021082P00LogArgument q11EdgeS002G021082P00LogK = q11EdgeS002G021082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G021082P00LogArgument q11EdgeS002G021082P00LogK q11EdgeS002G021082P00LogDown q11EdgeS002G021082P00LogUp q11EdgeS002G021082P00LogY q11EdgeS002G021082P00LogH0 q11EdgeS002G021082P00LogP6 q11EdgeS002G021082P00LogPositive
    q11EdgeS002G021082P00LogDown_exact q11EdgeS002G021082P00LogUp_exact q11EdgeS002G021082P00LogY_exact q11EdgeS002G021082P00LogH0_exact q11EdgeS002G021082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082P00LogDown = N3.frac (634299577939) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G021082P00LogUp = N3.frac (1268599155879) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G021082P00LogY = N3.frac (84543764051) (1184055391827) := rfl
  have hBridge7 : q11EdgeS002G021082P00LogH0 = N3.frac (298416317532339482619623259483402792549030455341664462914253886443464158943692846063672832533114260255924620725485873400884) (297908494907889898452626293399170571628143678033874051363311205007035185290049613354040986478196017830388782740648002835695) := rfl
  have hBridge8 : q11EdgeS002G021082P00LogP6 = N3.frac (133345681281747275082360583967460447737037280517194534567006125531771514149229050123457141104021765576136587328317378392615524983601) (7593888872133386331599433308644572010062183667608534347513662423619871469391595540018534277564331826748382678394548308752360867573764024482095921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (634299577939 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 634299577938 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G021082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1184055391827 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1184055391826 rfl
  have hInt15 : (0 : Int) * 1184055391827 ≤ (84543764051 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 84543764051 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G021082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1184055391827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (297908494907889898452626293399170571628143678033874051363311205007035185290049613354040986478196017830388782740648002835695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (352740159666753407986099666827957574905969232035051672865753372376744570610185241584188851918257994684272068575723545917503850326864765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (84543764051 : Int) * (298416317532339482619623259483402792549030455341664462914253886443464158943692846063672832533114260255924620725485873400884 : Int) * (352740159666753407986099666827957574905969232035051672865753372376744570610185241584188851918257994684272068575723545917503850326864765 : Int) = (25229238738422403780624844232276353843859731665218772942234320420185981404810729372223820076138448663300298009457142123137993830821084 : Int) * 1184055391827 * 297908494907889898452626293399170571628143678033874051363311205007035185290049613354040986478196017830388782740648002835695 := rfl
  have hBridge21 : (q11EdgeS002G021082P00LogY * q11EdgeS002G021082P00LogH0) = N3.frac (25229238738422403780624844232276353843859731665218772942234320420185981404810729372223820076138448663300298009457142123137993830821084) (352740159666753407986099666827957574905969232035051672865753372376744570610185241584188851918257994684272068575723545917503850326864765) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (352740159666753407986099666827957574905969232035051672865753372376744570610185241584188851918257994684272068575723545917503850326864765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (352740159666753407986099666827957574905969232035051672865753372376744570610185241584188851918257994684272068575723545917503850326864765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (25229238738422403780624844232276353843859731665218772942234320420185981404810729372223820076138448663300298009457142123137993830821084 : Int) * (352740159666753407986099666827957574905969232035051672865753372376744570610185241584188851918257994684272068575723545917503850326864765 : Int) = (50458477476844807561249688464552707687719463330437545884468640840371962809621458744447640152276897326600596018914284246275987661642168 : Int) * 1 * 352740159666753407986099666827957574905969232035051672865753372376744570610185241584188851918257994684272068575723545917503850326864765 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G021082P00LogY * q11EdgeS002G021082P00LogH0)) = N3.frac (50458477476844807561249688464552707687719463330437545884468640840371962809621458744447640152276897326600596018914284246275987661642168) (352740159666753407986099666827957574905969232035051672865753372376744570610185241584188851918257994684272068575723545917503850326864765) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1184055391827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (7593888872133386331599433308644572010062183667608534347513662423619871469391595540018534277564331826748382678394548308752360867573764024482095921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8991585063984591854270333157878303737650895869185463064894477344235033372393843894437351262863665296320002931604996625020456820566354820833384506485853437667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (84543764051 : Int) * (133345681281747275082360583967460447737037280517194534567006125531771514149229050123457141104021765576136587328317378392615524983601 : Int) * (8991585063984591854270333157878303737650895869185463064894477344235033372393843894437351262863665296320002931604996625020456820566354820833384506485853437667 : Int) = (11273545815503888877575284803047549555154896737836393978899729326429777796275428817192412957909429796037325715233620909668172584973058588327651 : Int) * 1184055391827 * 7593888872133386331599433308644572010062183667608534347513662423619871469391595540018534277564331826748382678394548308752360867573764024482095921 := rfl
  have hBridge31 : (q11EdgeS002G021082P00LogY * q11EdgeS002G021082P00LogP6) = N3.frac (11273545815503888877575284803047549555154896737836393978899729326429777796275428817192412957909429796037325715233620909668172584973058588327651) (8991585063984591854270333157878303737650895869185463064894477344235033372393843894437351262863665296320002931604996625020456820566354820833384506485853437667) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1184055391827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1184055391827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1401987170914590498397929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (84543764051 : Int) * (84543764051 : Int) * (1401987170914590498397929 : Int) = (7147648039911159930601 : Int) * 1184055391827 * 1184055391827 := rfl
  have hBridge36 : (q11EdgeS002G021082P00LogY * q11EdgeS002G021082P00LogY) = N3.frac (7147648039911159930601) (1401987170914590498397929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G021082P00LogY ^ 2) = (q11EdgeS002G021082P00LogY * q11EdgeS002G021082P00LogY) := pow_two q11EdgeS002G021082P00LogY
  have hBridge38 : (q11EdgeS002G021082P00LogY ^ 2) = N3.frac (7147648039911159930601) (1401987170914590498397929) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1401987170914590498397929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1401987170914590498397929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1401987170914590498397929 - (7147648039911159930601 : Int) * 1) * (1401987170914590498397929 : Int) = (1394839522874679338467328 : Int) * 1 * 1401987170914590498397929 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G021082P00LogY ^ 2)) = N3.frac (1394839522874679338467328) (1401987170914590498397929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (8991585063984591854270333157878303737650895869185463064894477344235033372393843894437351262863665296320002931604996625020456820566354820833384506485853437667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1401987170914590498397929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8945743927423864225370504850289776480882687184885325460287490606951868210632204551367906742322487076727024249873013376095128969101349022802376829659611398144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1394839522874679338467328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (11273545815503888877575284803047549555154896737836393978899729326429777796275428817192412957909429796037325715233620909668172584973058588327651 : Int) * 1401987170914590498397929 * (8945743927423864225370504850289776480882687184885325460287490606951868210632204551367906742322487076727024249873013376095128969101349022802376829659611398144 : Int) = (11273545815503888877575284803047549555154896737836393978899729326429777796275428817192412957909429796037325715233620909668172584973058588327651 : Int) * 8991585063984591854270333157878303737650895869185463064894477344235033372393843894437351262863665296320002931604996625020456820566354820833384506485853437667 * (1394839522874679338467328 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G021082P00LogY * q11EdgeS002G021082P00LogP6) / ((1 : Rat) - (q11EdgeS002G021082P00LogY ^ 2))) = N3.frac (11273545815503888877575284803047549555154896737836393978899729326429777796275428817192412957909429796037325715233620909668172584973058588327651) (8945743927423864225370504850289776480882687184885325460287490606951868210632204551367906742322487076727024249873013376095128969101349022802376829659611398144) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (8945743927423864225370504850289776480882687184885325460287490606951868210632204551367906742322487076727024249873013376095128969101349022802376829659611398144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4472871963711932112685252425144888240441343592442662730143745303475934105316102275683953371161243538363512124936506688047564484550674511401188414829805699072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (11273545815503888877575284803047549555154896737836393978899729326429777796275428817192412957909429796037325715233620909668172584973058588327651 : Int) * (4472871963711932112685252425144888240441343592442662730143745303475934105316102275683953371161243538363512124936506688047564484550674511401188414829805699072 : Int) = (11273545815503888877575284803047549555154896737836393978899729326429777796275428817192412957909429796037325715233620909668172584973058588327651 : Int) * 1 * 8945743927423864225370504850289776480882687184885325460287490606951868210632204551367906742322487076727024249873013376095128969101349022802376829659611398144 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G021082P00LogY * q11EdgeS002G021082P00LogP6) / ((1 : Rat) - (q11EdgeS002G021082P00LogY ^ 2)))) = N3.frac (11273545815503888877575284803047549555154896737836393978899729326429777796275428817192412957909429796037325715233620909668172584973058588327651) (4472871963711932112685252425144888240441343592442662730143745303475934105316102275683953371161243538363512124936506688047564484550674511401188414829805699072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G021082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G021082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G021082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G021082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1268599155879 : Int) * 549755813888 - (634299577939 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS002G021082P00LogUp - q11EdgeS002G021082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1268599155878 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (634299577939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1268599155878 : Int) = (1 : Int) * 1099511627776 * (634299577939 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G021082P00LogUp - q11EdgeS002G021082P00LogDown) / q11EdgeS002G021082P00LogDown) = N3.frac (1) (1268599155878) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (352740159666753407986099666827957574905969232035051672865753372376744570610185241584188851918257994684272068575723545917503850326864765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4472871963711932112685252425144888240441343592442662730143745303475934105316102275683953371161243538363512124936506688047564484550674511401188414829805699072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (82002652668052088732562961127656284408091299194782150052635330563725458597461875054205811804622798203331055623835955947538682216762366042355120938546437816320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((50458477476844807561249688464552707687719463330437545884468640840371962809621458744447640152276897326600596018914284246275987661642168 : Int) * 4472871963711932112685252425144888240441343592442662730143745303475934105316102275683953371161243538363512124936506688047564484550674511401188414829805699072 - (11273545815503888877575284803047549555154896737836393978899729326429777796275428817192412957909429796037325715233620909668172584973058588327651 : Int) * 352740159666753407986099666827957574905969232035051672865753372376744570610185241584188851918257994684272068575723545917503850326864765) * (82002652668052088732562961127656284408091299194782150052635330563725458597461875054205811804622798203331055623835955947538682216762366042355120938546437816320 : Int) = (11730246441463954176065163620246546940080149918106237701262182242382466772076923055203357074657095608239047620344696013549006361891080055100725537436663174249 : Int) * 352740159666753407986099666827957574905969232035051672865753372376744570610185241584188851918257994684272068575723545917503850326864765 * 4472871963711932112685252425144888240441343592442662730143745303475934105316102275683953371161243538363512124936506688047564484550674511401188414829805699072 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G021082P00LogY * q11EdgeS002G021082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G021082P00LogY * q11EdgeS002G021082P00LogP6) / ((1 : Rat) - (q11EdgeS002G021082P00LogY ^ 2))))) = N3.frac (11730246441463954176065163620246546940080149918106237701262182242382466772076923055203357074657095608239047620344696013549006361891080055100725537436663174249) (82002652668052088732562961127656284408091299194782150052635330563725458597461875054205811804622798203331055623835955947538682216762366042355120938546437816320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G021082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (82002652668052088732562961127656284408091299194782150052635330563725458597461875054205811804622798203331055623835955947538682216762366042355120938546437816320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7820382372670372842079444992795589867409830016592230801833661133167787418123424058361607723676948376019578516372294993165844175029980282054435819487232000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((11730246441463954176065163620246546940080149918106237701262182242382466772076923055203357074657095608239047620344696013549006361891080055100725537436663174249 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 82002652668052088732562961127656284408091299194782150052635330563725458597461875054205811804622798203331055623835955947538682216762366042355120938546437816320) * (7820382372670372842079444992795589867409830016592230801833661133167787418123424058361607723676948376019578516372294993165844175029980282054435819487232000000000000000000000 : Int) = (11960035460668327180356136303755942086953309934113668842308032232844688094300698152453002282600749641534175017012394194753500178128252337146380219150218997932606991363993113 : Int) * 82002652668052088732562961127656284408091299194782150052635330563725458597461875054205811804622798203331055623835955947538682216762366042355120938546437816320 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G021082P00LogY * q11EdgeS002G021082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G021082P00LogY * q11EdgeS002G021082P00LogP6) / ((1 : Rat) - (q11EdgeS002G021082P00LogY ^ 2))))) + ((q11EdgeS002G021082P00LogK : Rat) * L2.lo)) = N3.frac (11960035460668327180356136303755942086953309934113668842308032232844688094300698152453002282600749641534175017012394194753500178128252337146380219150218997932606991363993113) (7820382372670372842079444992795589867409830016592230801833661133167787418123424058361607723676948376019578516372294993165844175029980282054435819487232000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (352740159666753407986099666827957574905969232035051672865753372376744570610185241584188851918257994684272068575723545917503850326864765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4472871963711932112685252425144888240441343592442662730143745303475934105316102275683953371161243538363512124936506688047564484550674511401188414829805699072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (246007958004156266197688883382968853224273897584346450157905991691176375792385625162617435413868394609993166871507867842616046650287098127065362815639313448960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((50458477476844807561249688464552707687719463330437545884468640840371962809621458744447640152276897326600596018914284246275987661642168 : Int) * 4472871963711932112685252425144888240441343592442662730143745303475934105316102275683953371161243538363512124936506688047564484550674511401188414829805699072 + (11273545815503888877575284803047549555154896737836393978899729326429777796275428817192412957909429796037325715233620909668172584973058588327651 : Int) * 352740159666753407986099666827957574905969232035051672865753372376744570610185241584188851918257994684272068575723545917503850326864765) * (246007958004156266197688883382968853224273897584346450157905991691176375792385625162617435413868394609993166871507867842616046650287098127065362815639313448960 : Int) = (35190739324393102618235196288516174101568784984769780142427708730485079286456676441167661521141177990142512898311652146475694783973303664286523648754705564357 : Int) * 352740159666753407986099666827957574905969232035051672865753372376744570610185241584188851918257994684272068575723545917503850326864765 * 4472871963711932112685252425144888240441343592442662730143745303475934105316102275683953371161243538363512124936506688047564484550674511401188414829805699072 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G021082P00LogY * q11EdgeS002G021082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G021082P00LogY * q11EdgeS002G021082P00LogP6) / ((1 : Rat) - (q11EdgeS002G021082P00LogY ^ 2))))) = N3.frac (35190739324393102618235196288516174101568784984769780142427708730485079286456676441167661521141177990142512898311652146475694783973303664286523648754705564357) (246007958004156266197688883382968853224273897584346450157905991691176375792385625162617435413868394609993166871507867842616046650287098127065362815639313448960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (246007958004156266197688883382968853224273897584346450157905991691176375792385625162617435413868394609993166871507867842616046650287098127065362815639313448960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1268599155878 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (246007958004156266197688883382968853224273897584346450157905991691176375792385625162617435413868394609993166871507867842616046650287098127065362815639313448960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((35190739324393102618235196288516174101568784984769780142427708730485079286456676441167661521141177990142512898311652146475694783973303664286523648754705564357 : Int) * 1268599155878 + (1 : Int) * 246007958004156266197688883382968853224273897584346450157905991691176375792385625162617435413868394609993166871507867842616046650287098127065362815639313448960) * (246007958004156266197688883382968853224273897584346450157905991691176375792385625162617435413868394609993166871507867842616046650287098127065362815639313448960 : Int) = (35190739324587023571803775379178170042896474436634945982654624885445527457049934389547348993410739634901131132226466915128367030917666333228342922468590420677 : Int) * 246007958004156266197688883382968853224273897584346450157905991691176375792385625162617435413868394609993166871507867842616046650287098127065362815639313448960 * 1268599155878 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G021082P00LogY * q11EdgeS002G021082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G021082P00LogY * q11EdgeS002G021082P00LogP6) / ((1 : Rat) - (q11EdgeS002G021082P00LogY ^ 2))))) + ((q11EdgeS002G021082P00LogUp - q11EdgeS002G021082P00LogDown) / q11EdgeS002G021082P00LogDown)) = N3.frac (35190739324587023571803775379178170042896474436634945982654624885445527457049934389547348993410739634901131132226466915128367030917666333228342922468590420677) (246007958004156266197688883382968853224273897584346450157905991691176375792385625162617435413868394609993166871507867842616046650287098127065362815639313448960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G021082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (246007958004156266197688883382968853224273897584346450157905991691176375792385625162617435413868394609993166871507867842616046650287098127065362815639313448960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (23461147118011118526238334978386769602229490049776692405500983399503362254370272175084823171030845128058735549116884979497532525089940846163307458461696000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((35190739324587023571803775379178170042896474436634945982654624885445527457049934389547348993410739634901131132226466915128367030917666333228342922468590420677 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 246007958004156266197688883382968853224273897584346450157905991691176375792385625162617435413868394609993166871507867842616046650287098127065362815639313448960) * (23461147118011118526238334978386769602229490049776692405500983399503362254370272175084823171030845128058735549116884979497532525089940846163307458461696000000000000000000000 : Int) = (35880106382023593548600557313905960430920221326186886137492775168522583955404133146716729179900658964552821752661110240787193332902693899524639315007112138125378607075308981 : Int) * 246007958004156266197688883382968853224273897584346450157905991691176375792385625162617435413868394609993166871507867842616046650287098127065362815639313448960 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G021082P00LogY * q11EdgeS002G021082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G021082P00LogY * q11EdgeS002G021082P00LogP6) / ((1 : Rat) - (q11EdgeS002G021082P00LogY ^ 2))))) + ((q11EdgeS002G021082P00LogUp - q11EdgeS002G021082P00LogDown) / q11EdgeS002G021082P00LogDown)) + ((q11EdgeS002G021082P00LogK : Rat) * L2.hi)) = N3.frac (35880106382023593548600557313905960430920221326186886137492775168522583955404133146716729179900658964552821752661110240787193332902693899524639315007112138125378607075308981) (23461147118011118526238334978386769602229490049776692405500983399503362254370272175084823171030845128058735549116884979497532525089940846163307458461696000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (7820382372670372842079444992795589867409830016592230801833661133167787418123424058361607723676948376019578516372294993165844175029980282054435819487232000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1681528783499 : Int) * 7820382372670372842079444992795589867409830016592230801833661133167787418123424058361607723676948376019578516372294993165844175029980282054435819487232000000000000000000000 ≤ (11960035460668327180356136303755942086953309934113668842308032232844688094300698152453002282600749641534175017012394194753500178128252337146380219150218997932606991363993113 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4679133659703382484168817740638164293642494875524433329511440109048691723532532440252259084263784446349578995463265531742704572940501504928514960975523821902042189883506688 rfl
  have hInt114 : (11960035460668327180356136303755942086953309934113668842308032232844688094300698152453002282600749641534175017012394194753500178128252337146380219150218997932606991363993113 : Int) * 1099511627776 < ((1681528783499 : Int)+1) * 7820382372670372842079444992795589867409830016592230801833661133167787418123424058361607723676948376019578516372294993165844175029980282054435819487232000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3141248712966990357910627252157425573767335141067797472322221024119095694590891618109348639413163929669999520909029461423139602089478777125920858511708178097957810116493311 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G021082P00LogY * q11EdgeS002G021082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G021082P00LogY * q11EdgeS002G021082P00LogP6) / ((1 : Rat) - (q11EdgeS002G021082P00LogY ^ 2))))) + ((q11EdgeS002G021082P00LogK : Rat) * L2.lo))) = N3.frac (1681528783499) 1099511627776 := root129_rdn_cert (1681528783499 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (23461147118011118526238334978386769602229490049776692405500983399503362254370272175084823171030845128058735549116884979497532525089940846163307458461696000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1681528783501 : Int)-1) * 23461147118011118526238334978386769602229490049776692405500983399503362254370272175084823171030845128058735549116884979497532525089940846163307458461696000000000000000000000 < (35880106382023593548600557313905960430920221326186886137492775168522583955404133146716729179900658964552821752661110240787193332902693899524639315007112138125378607075308981 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11040372558950691761321272258005660723576604943693245161275766072957698930466214467021630929012424747678481655401940908084169345854132899183035780386781441660488317461856255 rfl
  have hInt118 : (35880106382023593548600557313905960430920221326186886137492775168522583955404133146716729179900658964552821752661110240787193332902693899524639315007112138125378607075308981 : Int) * 1099511627776 ≤ (1681528783501 : Int) * 23461147118011118526238334978386769602229490049776692405500983399503362254370272175084823171030845128058735549116884979497532525089940846163307458461696000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12420774559060426764917062720381108878652885106083447244225217326545663323904057708063192242018420380380253893714944071413363179235807946980271678074914558339511682538143744 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G021082P00LogY * q11EdgeS002G021082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G021082P00LogY * q11EdgeS002G021082P00LogP6) / ((1 : Rat) - (q11EdgeS002G021082P00LogY ^ 2))))) + ((q11EdgeS002G021082P00LogUp - q11EdgeS002G021082P00LogDown) / q11EdgeS002G021082P00LogDown)) + ((q11EdgeS002G021082P00LogK : Rat) * L2.hi))) = N3.frac (1681528783501) 1099511627776 := root129_rup_cert (1681528783501 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G021082P00LogPositive.lo = N3.frac (1681528783499) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G021082P00LogPositive.hi = N3.frac (1681528783501) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1681528783499 : Int) * 1099511627776 = (1681528783499 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G021082P00LogY * q11EdgeS002G021082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G021082P00LogY * q11EdgeS002G021082P00LogP6) / ((1 : Rat) - (q11EdgeS002G021082P00LogY ^ 2))))) + ((q11EdgeS002G021082P00LogK : Rat) * L2.lo))) = q11EdgeS002G021082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1681528783501 : Int) * 1099511627776 = (1681528783501 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G021082P00LogY * q11EdgeS002G021082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G021082P00LogY * q11EdgeS002G021082P00LogP6) / ((1 : Rat) - (q11EdgeS002G021082P00LogY ^ 2))))) + ((q11EdgeS002G021082P00LogUp - q11EdgeS002G021082P00LogDown) / q11EdgeS002G021082P00LogDown)) + ((q11EdgeS002G021082P00LogK : Rat) * L2.hi))) = q11EdgeS002G021082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G021082P00LogValue : QI := ⟨((1681528783499 : Rat) / 1099511627776), ((1681528783501 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G021082P00LogValue_exact : logI q11EdgeS002G021082P00LogArgument = q11EdgeS002G021082P00LogValue := by
  refine q11LogI082_exact q11EdgeS002G021082P00LogArgument q11EdgeS002G021082P00LogK q11EdgeS002G021082P00LogPositive q11EdgeS002G021082P00LogValue q11EdgeS002G021082P00LogK_exact q11EdgeS002G021082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082P00LogArgument = N3.frac (116786876403194008418728309195801732754994241) (25305181700208447147234873291750756025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25305181700208447147234873291750756025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25305181700208447147234873291750756024999999 rfl
  have hInt7 : (0 : Int) * 25305181700208447147234873291750756025000000 < (116786876403194008418728309195801732754994241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116786876403194008418728309195801732754994240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G021082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G021082P00LogPositive.lo = N3.frac (1681528783499) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G021082P00LogPositive.hi = N3.frac (1681528783501) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G021082P00LogValue.lo = N3.frac (1681528783499) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G021082P00LogValue.hi = N3.frac (1681528783501) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1681528783499 : Int) * 1099511627776 = (1681528783499 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G021082P00LogPositive.lo = q11EdgeS002G021082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1681528783501 : Int) * 1099511627776 = (1681528783501 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G021082P00LogPositive.hi = q11EdgeS002G021082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G021082P00AtanMagnitude : Rat := ((10769823675553317832671 : Rat) / 893182176650000000000)
def q11EdgeS002G021082P00AtanReduced : Rat := ((893182176650000000000 : Rat) / 10769823675553317832671)
def q11EdgeS002G021082P00AtanRatio : Rat := ((893182176650000000000 : Rat) / 10769823675553317832671)
def q11EdgeS002G021082P00AtanDown : Rat := ((91186654353 : Rat) / 1099511627776)
def q11EdgeS002G021082P00AtanUp : Rat := ((45593327177 : Rat) / 549755813888)
def q11EdgeS002G021082P00AtanIndex : Nat := 0
theorem q11EdgeS002G021082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G021082P00AtanArgument = q11EdgeS002G021082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G021082P00AtanArgument = N3.frac (10769823675553317832671) (893182176650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (893182176650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 893182176649999999999 rfl
  have hInt5 : (0 : Int) * 893182176650000000000 ≤ (10769823675553317832671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10769823675553317832671 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G021082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G021082P00AtanMagnitude = N3.frac (10769823675553317832671) (893182176650000000000) := rfl
  have hInt8 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10769823675553317832671 : Int) * 893182176650000000000 = (10769823675553317832671 : Int) * 893182176650000000000 := rfl
  have hBridge11 : q11EdgeS002G021082P00AtanArgument = q11EdgeS002G021082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G021082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G021082P00AtanMagnitude = q11EdgeS002G021082P00AtanReduced := by
  have hBridge1 : q11EdgeS002G021082P00AtanMagnitude = N3.frac (10769823675553317832671) (893182176650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (893182176650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 893182176649999999999 rfl
  have hInt5 : (1 : Int) * 893182176650000000000 < (10769823675553317832671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9876641498903317832670 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G021082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10769823675553317832671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10769823675553317832671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 893182176650000000000 * (10769823675553317832671 : Int) = (893182176650000000000 : Int) * 1 * (10769823675553317832671 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G021082P00AtanMagnitude) = N3.frac (893182176650000000000) (10769823675553317832671) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G021082P00AtanReduced = N3.frac (893182176650000000000) (10769823675553317832671) := rfl
  have hInt14 : (10769823675553317832671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10769823675553317832671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (893182176650000000000 : Int) * 10769823675553317832671 = (893182176650000000000 : Int) * 10769823675553317832671 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G021082P00AtanMagnitude) = q11EdgeS002G021082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G021082P00AtanIndex_exact : atIdx q11EdgeS002G021082P00AtanReduced = q11EdgeS002G021082P00AtanIndex := by
  have hBridge1 : q11EdgeS002G021082P00AtanReduced = N3.frac (893182176650000000000) (10769823675553317832671) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (10769823675553317832671 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10769823675553317832670 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (893182176650000000000 : Int) * 8 < (1 : Int) * 10769823675553317832671 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3624366262353317832670 rfl
  have hBridge13 : q11EdgeS002G021082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G021082P00AtanIndex]
theorem q11EdgeS002G021082P00AtanRatio_exact : (q11EdgeS002G021082P00AtanReduced - (q11EdgeS002G021082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G021082P00AtanReduced * ((q11EdgeS002G021082P00AtanIndex : Rat) / 4)) = q11EdgeS002G021082P00AtanRatio := by
  have hBridge1 : q11EdgeS002G021082P00AtanReduced = N3.frac (893182176650000000000) (10769823675553317832671) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G021082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G021082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G021082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G021082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10769823675553317832671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10769823675553317832671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((893182176650000000000 : Int) * 1 - (0 : Int) * 10769823675553317832671) * (10769823675553317832671 : Int) = (893182176650000000000 : Int) * 10769823675553317832671 * 1 := rfl
  have hBridge16 : (q11EdgeS002G021082P00AtanReduced - ((q11EdgeS002G021082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (893182176650000000000) (10769823675553317832671) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10769823675553317832671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (893182176650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 10769823675553317832671 * 1 := rfl
  have hBridge22 : (q11EdgeS002G021082P00AtanReduced * ((q11EdgeS002G021082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G021082P00AtanReduced * ((q11EdgeS002G021082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (10769823675553317832671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10769823675553317832671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (893182176650000000000 : Int) * 1 * (10769823675553317832671 : Int) = (893182176650000000000 : Int) * 10769823675553317832671 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G021082P00AtanReduced - ((q11EdgeS002G021082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G021082P00AtanReduced * ((q11EdgeS002G021082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (893182176650000000000) (10769823675553317832671) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G021082P00AtanRatio = N3.frac (893182176650000000000) (10769823675553317832671) := rfl
  have hInt35 : (10769823675553317832671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (10769823675553317832671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (893182176650000000000 : Int) * 10769823675553317832671 = (893182176650000000000 : Int) * 10769823675553317832671 := rfl
  have hBridge38 : ((q11EdgeS002G021082P00AtanReduced - ((q11EdgeS002G021082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G021082P00AtanReduced * ((q11EdgeS002G021082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G021082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G021082P00AtanDown_exact : rdn q11EdgeS002G021082P00AtanRatio = q11EdgeS002G021082P00AtanDown := by
  have hBridge1 : q11EdgeS002G021082P00AtanRatio = N3.frac (893182176650000000000) (10769823675553317832671) := rfl
  have hInt2 : 0 < (10769823675553317832671 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (91186654353 : Int) * 10769823675553317832671 ≤ (893182176650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3515869400278432233137 rfl
  have hInt4 : (893182176650000000000 : Int) * 1099511627776 < ((91186654353 : Int)+1) * 10769823675553317832671 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7253954275274885599533 rfl
  have hBridge5 : (rdn q11EdgeS002G021082P00AtanRatio) = N3.frac (91186654353) 1099511627776 := root129_rdn_cert (91186654353 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G021082P00AtanDown = N3.frac (91186654353) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (91186654353 : Int) * 1099511627776 = (91186654353 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G021082P00AtanRatio) = q11EdgeS002G021082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G021082P00AtanUp_exact : rup q11EdgeS002G021082P00AtanRatio = q11EdgeS002G021082P00AtanUp := by
  have hBridge1 : q11EdgeS002G021082P00AtanRatio = N3.frac (893182176650000000000) (10769823675553317832671) := rfl
  have hInt2 : 0 < (10769823675553317832671 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((91186654354 : Int)-1) * 10769823675553317832671 < (893182176650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3515869400278432233136 rfl
  have hInt4 : (893182176650000000000 : Int) * 1099511627776 ≤ (91186654354 : Int) * 10769823675553317832671 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7253954275274885599534 rfl
  have hBridge5 : (rup q11EdgeS002G021082P00AtanRatio) = N3.frac (91186654354) 1099511627776 := root129_rup_cert (91186654354 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G021082P00AtanUp = N3.frac (45593327177) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (91186654354 : Int) * 549755813888 = (45593327177 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G021082P00AtanRatio) = q11EdgeS002G021082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G021082P00AtanH0 : Rat := ((991896267718636491155295606388390238140829684892934237416951773263075655706493427452458458810390617063884230948700387097597 : Rat) / (385 * 2 ^ 400))
def q11EdgeS002G021082P00AtanH1 : Rat := ((818977892509503286257357672197613417157130143800317036229248450079111186755765879650509515280217321 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS002G021082P00AtanH2 : Rat := ((135382397704709306375341184973445200867685420396043131047295100534355104957 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G021082P00AtanH3 : Rat := ((15990999613367725065573138683357651341274969860551 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G021082P00AtanH4 : Rat := ((13223348962372079477130455 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G021082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G021082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G021082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G021082P00AtanP1 : Rat := ((8315005932093493848609 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G021082P00AtanP2 : Rat := ((69139323650749992435587430996903722611234881 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G021082P00AtanP3 : Rat := ((574893886296918184809196489625975833602908315949877416126754130529 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G021082P00AtanP4 : Rat := ((4780246074883157261978824827787375617848852803196123814880318038429600143862243751084161 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G021082P00AtanP5 : Rat := ((39747774469520092443081698883856293897338259530427176562362658030872769156741319061049391384057970828151782049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G021082P00AtanP6 : Rat := ((330502980501573894266210685387660028096768811621807061434658179336615362072863962509811336979500435494697725234493075734162769819841 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G021082P00AtanH6_exact : hsum (-q11EdgeS002G021082P00AtanDown ^ 2) 6 0 = q11EdgeS002G021082P00AtanH6 := by
  have hBridge1 : q11EdgeS002G021082P00AtanDown = N3.frac (91186654353) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91186654353 : Int) * (91186654353 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8315005932093493848609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G021082P00AtanDown * q11EdgeS002G021082P00AtanDown) = N3.frac (8315005932093493848609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P00AtanDown ^ 2) = (q11EdgeS002G021082P00AtanDown * q11EdgeS002G021082P00AtanDown) := pow_two q11EdgeS002G021082P00AtanDown
  have hBridge8 : (q11EdgeS002G021082P00AtanDown ^ 2) = N3.frac (8315005932093493848609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P00AtanDown ^ 2)) = N3.frac (-8315005932093493848609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8315005932093493848609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G021082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G021082P00AtanH5_exact : hsum (-q11EdgeS002G021082P00AtanDown ^ 2) 5 1 = q11EdgeS002G021082P00AtanH5 := by
  have hBridge1 : q11EdgeS002G021082P00AtanDown = N3.frac (91186654353) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91186654353 : Int) * (91186654353 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8315005932093493848609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G021082P00AtanDown * q11EdgeS002G021082P00AtanDown) = N3.frac (8315005932093493848609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P00AtanDown ^ 2) = (q11EdgeS002G021082P00AtanDown * q11EdgeS002G021082P00AtanDown) := pow_two q11EdgeS002G021082P00AtanDown
  have hBridge8 : (q11EdgeS002G021082P00AtanDown ^ 2) = N3.frac (8315005932093493848609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P00AtanDown ^ 2)) = N3.frac (-8315005932093493848609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8315005932093493848609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8315005932093493848609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G021082P00AtanDown ^ 2)) * q11EdgeS002G021082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G021082P00AtanDown ^ 2)) * q11EdgeS002G021082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G021082P00AtanDown ^ 2)) * q11EdgeS002G021082P00AtanH6)) = q11EdgeS002G021082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082P00AtanDown ^ 2) 5 0 q11EdgeS002G021082P00AtanH6 q11EdgeS002G021082P00AtanH5 q11EdgeS002G021082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fc7bf0d1471d87ea : q11EdgeS002G021082P00AtanH4 = N3.frac (13223348962372079477130455) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G021082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P00AtanH4_exact : hsum (-q11EdgeS002G021082P00AtanDown ^ 2) 4 2 = q11EdgeS002G021082P00AtanH4 := by
  have hBridge1 : q11EdgeS002G021082P00AtanDown = N3.frac (91186654353) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91186654353 : Int) * (91186654353 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8315005932093493848609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G021082P00AtanDown * q11EdgeS002G021082P00AtanDown) = N3.frac (8315005932093493848609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P00AtanDown ^ 2) = (q11EdgeS002G021082P00AtanDown * q11EdgeS002G021082P00AtanDown) := pow_two q11EdgeS002G021082P00AtanDown
  have hBridge8 : (q11EdgeS002G021082P00AtanDown ^ 2) = N3.frac (8315005932093493848609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P00AtanDown ^ 2)) = N3.frac (-8315005932093493848609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8315005932093493848609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P00AtanH4 = N3.frac (13223348962372079477130455) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fc7bf0d1471d87ea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8315005932093493848609 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8315005932093493848609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G021082P00AtanDown ^ 2)) * q11EdgeS002G021082P00AtanH5) = N3.frac (-8315005932093493848609) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8315005932093493848609 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13223348962372079477130455 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G021082P00AtanDown ^ 2)) * q11EdgeS002G021082P00AtanH5)) = N3.frac (13223348962372079477130455) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13223348962372079477130455 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13223348962372079477130455 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G021082P00AtanDown ^ 2)) * q11EdgeS002G021082P00AtanH5)) = q11EdgeS002G021082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082P00AtanDown ^ 2) 4 1 q11EdgeS002G021082P00AtanH5 q11EdgeS002G021082P00AtanH4 q11EdgeS002G021082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_65a78eebf54d1222 : q11EdgeS002G021082P00AtanH3 = N3.frac (15990999613367725065573138683357651341274969860551) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G021082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P00AtanH3_exact : hsum (-q11EdgeS002G021082P00AtanDown ^ 2) 3 3 = q11EdgeS002G021082P00AtanH3 := by
  have hBridge1 : q11EdgeS002G021082P00AtanDown = N3.frac (91186654353) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91186654353 : Int) * (91186654353 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8315005932093493848609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G021082P00AtanDown * q11EdgeS002G021082P00AtanDown) = N3.frac (8315005932093493848609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P00AtanDown ^ 2) = (q11EdgeS002G021082P00AtanDown * q11EdgeS002G021082P00AtanDown) := pow_two q11EdgeS002G021082P00AtanDown
  have hBridge8 : (q11EdgeS002G021082P00AtanDown ^ 2) = N3.frac (8315005932093493848609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P00AtanDown ^ 2)) = N3.frac (-8315005932093493848609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8315005932093493848609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P00AtanH3 = N3.frac (15990999613367725065573138683357651341274969860551) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_65a78eebf54d1222
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082P00AtanH4 = N3.frac (13223348962372079477130455) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fc7bf0d1471d87ea
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8315005932093493848609 : Int) * (13223348962372079477130455 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-12216913896029576381056353788780267848612587455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082P00AtanDown ^ 2)) * q11EdgeS002G021082P00AtanH4) = N3.frac (-12216913896029576381056353788780267848612587455) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-12216913896029576381056353788780267848612587455 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15990999613367725065573138683357651341274969860551 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G021082P00AtanDown ^ 2)) * q11EdgeS002G021082P00AtanH4)) = N3.frac (15990999613367725065573138683357651341274969860551) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15990999613367725065573138683357651341274969860551 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15990999613367725065573138683357651341274969860551 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G021082P00AtanDown ^ 2)) * q11EdgeS002G021082P00AtanH4)) = q11EdgeS002G021082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082P00AtanDown ^ 2) 3 2 q11EdgeS002G021082P00AtanH4 q11EdgeS002G021082P00AtanH3 q11EdgeS002G021082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c4b37f82cb87f4b6 : q11EdgeS002G021082P00AtanH2 = N3.frac (135382397704709306375341184973445200867685420396043131047295100534355104957) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G021082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P00AtanH2_exact : hsum (-q11EdgeS002G021082P00AtanDown ^ 2) 2 4 = q11EdgeS002G021082P00AtanH2 := by
  have hBridge1 : q11EdgeS002G021082P00AtanDown = N3.frac (91186654353) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91186654353 : Int) * (91186654353 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8315005932093493848609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G021082P00AtanDown * q11EdgeS002G021082P00AtanDown) = N3.frac (8315005932093493848609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P00AtanDown ^ 2) = (q11EdgeS002G021082P00AtanDown * q11EdgeS002G021082P00AtanDown) := pow_two q11EdgeS002G021082P00AtanDown
  have hBridge8 : (q11EdgeS002G021082P00AtanDown ^ 2) = N3.frac (8315005932093493848609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P00AtanDown ^ 2)) = N3.frac (-8315005932093493848609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8315005932093493848609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P00AtanH2 = N3.frac (135382397704709306375341184973445200867685420396043131047295100534355104957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c4b37f82cb87f4b6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082P00AtanH3 = N3.frac (15990999613367725065573138683357651341274969860551) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_65a78eebf54d1222
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-8315005932093493848609 : Int) * (15990999613367725065573138683357651341274969860551 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-132965256645257400514544516751904970206167932675905745613715393035323559 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082P00AtanDown ^ 2)) * q11EdgeS002G021082P00AtanH3) = N3.frac (-132965256645257400514544516751904970206167932675905745613715393035323559) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-132965256645257400514544516751904970206167932675905745613715393035323559 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135382397704709306375341184973445200867685420396043131047295100534355104957 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G021082P00AtanDown ^ 2)) * q11EdgeS002G021082P00AtanH3)) = N3.frac (135382397704709306375341184973445200867685420396043131047295100534355104957) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135382397704709306375341184973445200867685420396043131047295100534355104957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135382397704709306375341184973445200867685420396043131047295100534355104957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G021082P00AtanDown ^ 2)) * q11EdgeS002G021082P00AtanH3)) = q11EdgeS002G021082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082P00AtanDown ^ 2) 2 3 q11EdgeS002G021082P00AtanH3 q11EdgeS002G021082P00AtanH2 q11EdgeS002G021082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bbcbb18f8b071ee1 : q11EdgeS002G021082P00AtanH1 = N3.frac (818977892509503286257357672197613417157130143800317036229248450079111186755765879650509515280217321) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G021082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P00AtanH1_exact : hsum (-q11EdgeS002G021082P00AtanDown ^ 2) 1 5 = q11EdgeS002G021082P00AtanH1 := by
  have hBridge1 : q11EdgeS002G021082P00AtanDown = N3.frac (91186654353) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91186654353 : Int) * (91186654353 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8315005932093493848609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G021082P00AtanDown * q11EdgeS002G021082P00AtanDown) = N3.frac (8315005932093493848609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P00AtanDown ^ 2) = (q11EdgeS002G021082P00AtanDown * q11EdgeS002G021082P00AtanDown) := pow_two q11EdgeS002G021082P00AtanDown
  have hBridge8 : (q11EdgeS002G021082P00AtanDown ^ 2) = N3.frac (8315005932093493848609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P00AtanDown ^ 2)) = N3.frac (-8315005932093493848609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8315005932093493848609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P00AtanH1 = N3.frac (818977892509503286257357672197613417157130143800317036229248450079111186755765879650509515280217321) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bbcbb18f8b071ee1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082P00AtanH2 = N3.frac (135382397704709306375341184973445200867685420396043131047295100534355104957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c4b37f82cb87f4b6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-8315005932093493848609 : Int) * (135382397704709306375341184973445200867685420396043131047295100534355104957 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1125705440015698488241894892554715654970365768998093400120856310814469223260244036110296063454813 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082P00AtanDown ^ 2)) * q11EdgeS002G021082P00AtanH2) = N3.frac (-1125705440015698488241894892554715654970365768998093400120856310814469223260244036110296063454813) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1125705440015698488241894892554715654970365768998093400120856310814469223260244036110296063454813 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (818977892509503286257357672197613417157130143800317036229248450079111186755765879650509515280217321 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G021082P00AtanDown ^ 2)) * q11EdgeS002G021082P00AtanH2)) = N3.frac (818977892509503286257357672197613417157130143800317036229248450079111186755765879650509515280217321) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (818977892509503286257357672197613417157130143800317036229248450079111186755765879650509515280217321 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (818977892509503286257357672197613417157130143800317036229248450079111186755765879650509515280217321 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G021082P00AtanDown ^ 2)) * q11EdgeS002G021082P00AtanH2)) = q11EdgeS002G021082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082P00AtanDown ^ 2) 1 4 q11EdgeS002G021082P00AtanH2 q11EdgeS002G021082P00AtanH1 q11EdgeS002G021082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3f785851ed48e85d : q11EdgeS002G021082P00AtanH0 = N3.frac (991896267718636491155295606388390238140829684892934237416951773263075655706493427452458458810390617063884230948700387097597) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G021082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P00AtanH0_exact : hsum (-q11EdgeS002G021082P00AtanDown ^ 2) 0 6 = q11EdgeS002G021082P00AtanH0 := by
  have hBridge1 : q11EdgeS002G021082P00AtanDown = N3.frac (91186654353) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91186654353 : Int) * (91186654353 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8315005932093493848609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G021082P00AtanDown * q11EdgeS002G021082P00AtanDown) = N3.frac (8315005932093493848609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P00AtanDown ^ 2) = (q11EdgeS002G021082P00AtanDown * q11EdgeS002G021082P00AtanDown) := pow_two q11EdgeS002G021082P00AtanDown
  have hBridge8 : (q11EdgeS002G021082P00AtanDown ^ 2) = N3.frac (8315005932093493848609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P00AtanDown ^ 2)) = N3.frac (-8315005932093493848609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8315005932093493848609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P00AtanH0 = N3.frac (991896267718636491155295606388390238140829684892934237416951773263075655706493427452458458810390617063884230948700387097597) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3f785851ed48e85d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082P00AtanH1 = N3.frac (818977892509503286257357672197613417157130143800317036229248450079111186755765879650509515280217321) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bbcbb18f8b071ee1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-8315005932093493848609 : Int) * (818977892509503286257357672197613417157130143800317036229248450079111186755765879650509515280217321 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-2269935344823315862233274832769333476107045346316815022852079005073678769990432479955002202462448038938490260807397852163 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082P00AtanDown ^ 2)) * q11EdgeS002G021082P00AtanH1) = N3.frac (-2269935344823315862233274832769333476107045346316815022852079005073678769990432479955002202462448038938490260807397852163) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-2269935344823315862233274832769333476107045346316815022852079005073678769990432479955002202462448038938490260807397852163 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (991896267718636491155295606388390238140829684892934237416951773263075655706493427452458458810390617063884230948700387097597 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G021082P00AtanDown ^ 2)) * q11EdgeS002G021082P00AtanH1)) = N3.frac (991896267718636491155295606388390238140829684892934237416951773263075655706493427452458458810390617063884230948700387097597) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (991896267718636491155295606388390238140829684892934237416951773263075655706493427452458458810390617063884230948700387097597 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (991896267718636491155295606388390238140829684892934237416951773263075655706493427452458458810390617063884230948700387097597 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G021082P00AtanDown ^ 2)) * q11EdgeS002G021082P00AtanH1)) = q11EdgeS002G021082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082P00AtanDown ^ 2) 0 5 q11EdgeS002G021082P00AtanH1 q11EdgeS002G021082P00AtanH0 q11EdgeS002G021082P00AtanH1_exact hBridge33
theorem q11EdgeS002G021082P00AtanP0_exact : (q11EdgeS002G021082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G021082P00AtanP0 := by
  have hBridge1 : q11EdgeS002G021082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G021082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ea7e62e45d08c177 : q11EdgeS002G021082P00AtanP1 = N3.frac (8315005932093493848609) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G021082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P00AtanP1_exact : (q11EdgeS002G021082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G021082P00AtanP1 := by
  have hBridge1 : q11EdgeS002G021082P00AtanP1 = N3.frac (8315005932093493848609) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ea7e62e45d08c177
  have hBridge2 : q11EdgeS002G021082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G021082P00AtanDown = N3.frac (91186654353) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (91186654353 : Int) * (91186654353 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8315005932093493848609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G021082P00AtanDown * q11EdgeS002G021082P00AtanDown) = N3.frac (8315005932093493848609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P00AtanDown ^ 2) = (q11EdgeS002G021082P00AtanDown * q11EdgeS002G021082P00AtanDown) := pow_two q11EdgeS002G021082P00AtanDown
  have hBridge10 : (q11EdgeS002G021082P00AtanDown ^ 2) = N3.frac (8315005932093493848609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8315005932093493848609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8315005932093493848609 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P00AtanP0 * (q11EdgeS002G021082P00AtanDown ^ 2)) = N3.frac (8315005932093493848609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8315005932093493848609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8315005932093493848609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082P00AtanP0 * (q11EdgeS002G021082P00AtanDown ^ 2)) = q11EdgeS002G021082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P00AtanDown ^ 2) 0 q11EdgeS002G021082P00AtanP0 q11EdgeS002G021082P00AtanP1 q11EdgeS002G021082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c50fcdccae2086b3 : q11EdgeS002G021082P00AtanP2 = N3.frac (69139323650749992435587430996903722611234881) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G021082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P00AtanP2_exact : (q11EdgeS002G021082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G021082P00AtanP2 := by
  have hBridge1 : q11EdgeS002G021082P00AtanP2 = N3.frac (69139323650749992435587430996903722611234881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c50fcdccae2086b3
  have hBridge2 : q11EdgeS002G021082P00AtanP1 = N3.frac (8315005932093493848609) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ea7e62e45d08c177
  have hBridge3 : q11EdgeS002G021082P00AtanDown = N3.frac (91186654353) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (91186654353 : Int) * (91186654353 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8315005932093493848609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G021082P00AtanDown * q11EdgeS002G021082P00AtanDown) = N3.frac (8315005932093493848609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P00AtanDown ^ 2) = (q11EdgeS002G021082P00AtanDown * q11EdgeS002G021082P00AtanDown) := pow_two q11EdgeS002G021082P00AtanDown
  have hBridge10 : (q11EdgeS002G021082P00AtanDown ^ 2) = N3.frac (8315005932093493848609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8315005932093493848609 : Int) * (8315005932093493848609 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (69139323650749992435587430996903722611234881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P00AtanP1 * (q11EdgeS002G021082P00AtanDown ^ 2)) = N3.frac (69139323650749992435587430996903722611234881) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (69139323650749992435587430996903722611234881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (69139323650749992435587430996903722611234881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082P00AtanP1 * (q11EdgeS002G021082P00AtanDown ^ 2)) = q11EdgeS002G021082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P00AtanDown ^ 2) 1 q11EdgeS002G021082P00AtanP1 q11EdgeS002G021082P00AtanP2 q11EdgeS002G021082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_82202e3df4fb2927 : q11EdgeS002G021082P00AtanP3 = N3.frac (574893886296918184809196489625975833602908315949877416126754130529) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G021082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P00AtanP3_exact : (q11EdgeS002G021082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G021082P00AtanP3 := by
  have hBridge1 : q11EdgeS002G021082P00AtanP3 = N3.frac (574893886296918184809196489625975833602908315949877416126754130529) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_82202e3df4fb2927
  have hBridge2 : q11EdgeS002G021082P00AtanP2 = N3.frac (69139323650749992435587430996903722611234881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c50fcdccae2086b3
  have hBridge3 : q11EdgeS002G021082P00AtanDown = N3.frac (91186654353) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (91186654353 : Int) * (91186654353 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8315005932093493848609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G021082P00AtanDown * q11EdgeS002G021082P00AtanDown) = N3.frac (8315005932093493848609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P00AtanDown ^ 2) = (q11EdgeS002G021082P00AtanDown * q11EdgeS002G021082P00AtanDown) := pow_two q11EdgeS002G021082P00AtanDown
  have hBridge10 : (q11EdgeS002G021082P00AtanDown ^ 2) = N3.frac (8315005932093493848609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (69139323650749992435587430996903722611234881 : Int) * (8315005932093493848609 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (574893886296918184809196489625975833602908315949877416126754130529 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P00AtanP2 * (q11EdgeS002G021082P00AtanDown ^ 2)) = N3.frac (574893886296918184809196489625975833602908315949877416126754130529) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (574893886296918184809196489625975833602908315949877416126754130529 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (574893886296918184809196489625975833602908315949877416126754130529 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082P00AtanP2 * (q11EdgeS002G021082P00AtanDown ^ 2)) = q11EdgeS002G021082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P00AtanDown ^ 2) 2 q11EdgeS002G021082P00AtanP2 q11EdgeS002G021082P00AtanP3 q11EdgeS002G021082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2980561496a1658b : q11EdgeS002G021082P00AtanP4 = N3.frac (4780246074883157261978824827787375617848852803196123814880318038429600143862243751084161) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G021082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P00AtanP4_exact : (q11EdgeS002G021082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G021082P00AtanP4 := by
  have hBridge1 : q11EdgeS002G021082P00AtanP4 = N3.frac (4780246074883157261978824827787375617848852803196123814880318038429600143862243751084161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2980561496a1658b
  have hBridge2 : q11EdgeS002G021082P00AtanP3 = N3.frac (574893886296918184809196489625975833602908315949877416126754130529) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_82202e3df4fb2927
  have hBridge3 : q11EdgeS002G021082P00AtanDown = N3.frac (91186654353) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (91186654353 : Int) * (91186654353 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8315005932093493848609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G021082P00AtanDown * q11EdgeS002G021082P00AtanDown) = N3.frac (8315005932093493848609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P00AtanDown ^ 2) = (q11EdgeS002G021082P00AtanDown * q11EdgeS002G021082P00AtanDown) := pow_two q11EdgeS002G021082P00AtanDown
  have hBridge10 : (q11EdgeS002G021082P00AtanDown ^ 2) = N3.frac (8315005932093493848609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (574893886296918184809196489625975833602908315949877416126754130529 : Int) * (8315005932093493848609 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (4780246074883157261978824827787375617848852803196123814880318038429600143862243751084161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P00AtanP3 * (q11EdgeS002G021082P00AtanDown ^ 2)) = N3.frac (4780246074883157261978824827787375617848852803196123814880318038429600143862243751084161) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4780246074883157261978824827787375617848852803196123814880318038429600143862243751084161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (4780246074883157261978824827787375617848852803196123814880318038429600143862243751084161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082P00AtanP3 * (q11EdgeS002G021082P00AtanDown ^ 2)) = q11EdgeS002G021082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P00AtanDown ^ 2) 3 q11EdgeS002G021082P00AtanP3 q11EdgeS002G021082P00AtanP4 q11EdgeS002G021082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5aeac222bd370c21 : q11EdgeS002G021082P00AtanP5 = N3.frac (39747774469520092443081698883856293897338259530427176562362658030872769156741319061049391384057970828151782049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G021082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P00AtanP5_exact : (q11EdgeS002G021082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G021082P00AtanP5 := by
  have hBridge1 : q11EdgeS002G021082P00AtanP5 = N3.frac (39747774469520092443081698883856293897338259530427176562362658030872769156741319061049391384057970828151782049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5aeac222bd370c21
  have hBridge2 : q11EdgeS002G021082P00AtanP4 = N3.frac (4780246074883157261978824827787375617848852803196123814880318038429600143862243751084161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2980561496a1658b
  have hBridge3 : q11EdgeS002G021082P00AtanDown = N3.frac (91186654353) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (91186654353 : Int) * (91186654353 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8315005932093493848609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G021082P00AtanDown * q11EdgeS002G021082P00AtanDown) = N3.frac (8315005932093493848609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P00AtanDown ^ 2) = (q11EdgeS002G021082P00AtanDown * q11EdgeS002G021082P00AtanDown) := pow_two q11EdgeS002G021082P00AtanDown
  have hBridge10 : (q11EdgeS002G021082P00AtanDown ^ 2) = N3.frac (8315005932093493848609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4780246074883157261978824827787375617848852803196123814880318038429600143862243751084161 : Int) * (8315005932093493848609 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (39747774469520092443081698883856293897338259530427176562362658030872769156741319061049391384057970828151782049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P00AtanP4 * (q11EdgeS002G021082P00AtanDown ^ 2)) = N3.frac (39747774469520092443081698883856293897338259530427176562362658030872769156741319061049391384057970828151782049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39747774469520092443081698883856293897338259530427176562362658030872769156741319061049391384057970828151782049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (39747774469520092443081698883856293897338259530427176562362658030872769156741319061049391384057970828151782049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082P00AtanP4 * (q11EdgeS002G021082P00AtanDown ^ 2)) = q11EdgeS002G021082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P00AtanDown ^ 2) 4 q11EdgeS002G021082P00AtanP4 q11EdgeS002G021082P00AtanP5 q11EdgeS002G021082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6e9fb6011e199574 : q11EdgeS002G021082P00AtanP6 = N3.frac (330502980501573894266210685387660028096768811621807061434658179336615362072863962509811336979500435494697725234493075734162769819841) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G021082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P00AtanP6_exact : (q11EdgeS002G021082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G021082P00AtanP6 := by
  have hBridge1 : q11EdgeS002G021082P00AtanP6 = N3.frac (330502980501573894266210685387660028096768811621807061434658179336615362072863962509811336979500435494697725234493075734162769819841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6e9fb6011e199574
  have hBridge2 : q11EdgeS002G021082P00AtanP5 = N3.frac (39747774469520092443081698883856293897338259530427176562362658030872769156741319061049391384057970828151782049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5aeac222bd370c21
  have hBridge3 : q11EdgeS002G021082P00AtanDown = N3.frac (91186654353) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (91186654353 : Int) * (91186654353 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8315005932093493848609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G021082P00AtanDown * q11EdgeS002G021082P00AtanDown) = N3.frac (8315005932093493848609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P00AtanDown ^ 2) = (q11EdgeS002G021082P00AtanDown * q11EdgeS002G021082P00AtanDown) := pow_two q11EdgeS002G021082P00AtanDown
  have hBridge10 : (q11EdgeS002G021082P00AtanDown ^ 2) = N3.frac (8315005932093493848609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (39747774469520092443081698883856293897338259530427176562362658030872769156741319061049391384057970828151782049 : Int) * (8315005932093493848609 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (330502980501573894266210685387660028096768811621807061434658179336615362072863962509811336979500435494697725234493075734162769819841 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P00AtanP5 * (q11EdgeS002G021082P00AtanDown ^ 2)) = N3.frac (330502980501573894266210685387660028096768811621807061434658179336615362072863962509811336979500435494697725234493075734162769819841) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (330502980501573894266210685387660028096768811621807061434658179336615362072863962509811336979500435494697725234493075734162769819841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (330502980501573894266210685387660028096768811621807061434658179336615362072863962509811336979500435494697725234493075734162769819841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082P00AtanP5 * (q11EdgeS002G021082P00AtanDown ^ 2)) = q11EdgeS002G021082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P00AtanDown ^ 2) 5 q11EdgeS002G021082P00AtanP5 q11EdgeS002G021082P00AtanP6 q11EdgeS002G021082P00AtanP5_exact hBridge19
def q11EdgeS002G021082P00AtanSeries : QI := ⟨((1421479311406108914341097101695261563209160830971988649944894249012537846310782797366171793854981133970442924945355138102472170609285949289965631513212399744303 : Rat) / (5005 * 2 ^ 520)), ((1421479311421756471680433780467623542008473978565011405079999791005786515438712064537495571891330898546178122956218784232741894033074676481438629646008663837393 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G021082P00AtanShifted : QI := ⟨((1421479311406108914341097101695261563209160830971988649944894249012537846310782797366171793854981133970442924945355138102472170609285949289965631513212399744303 : Rat) / (5005 * 2 ^ 520)), ((1421479311421756471680433780467623542008473978565011405079999791005786515438712064537495571891330898546178122956218784232741894033074676481438629646008663837393 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G021082P00AtanPositive : QI := ⟨((487584611087006742781129310385634673745168269720988243056228201740431432536899500147543495506989357646961918488331432353440026287505612539509762194418172756121850399293999923 : Rat) / (95462799072265625 * 2 ^ 520)), ((487584611087305196253748032528707683862852141588006536203624086276913133015700798121259904944523936655596842909921094833783332705353715708524931090285381591700670294637638861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G021082P00AtanValue : QI := ⟨((1636130374245 : Rat) / 1099511627776), ((1636130374247 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_3192b1e935dbc405 : q11EdgeS002G021082P00AtanSeries.lo = N3.frac (1421479311406108914341097101695261563209160830971988649944894249012537846310782797366171793854981133970442924945355138102472170609285949289965631513212399744303) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G021082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3ce72a671d55a605 : q11EdgeS002G021082P00AtanSeries.hi = N3.frac (1421479311421756471680433780467623542008473978565011405079999791005786515438712064537495571891330898546178122956218784232741894033074676481438629646008663837393) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G021082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P00AtanSeries_exact : atser q11EdgeS002G021082P00AtanRatio = q11EdgeS002G021082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G021082P00AtanRatio q11EdgeS002G021082P00AtanDown q11EdgeS002G021082P00AtanUp q11EdgeS002G021082P00AtanH0 q11EdgeS002G021082P00AtanP6 q11EdgeS002G021082P00AtanSeries
    q11EdgeS002G021082P00AtanDown_exact q11EdgeS002G021082P00AtanUp_exact q11EdgeS002G021082P00AtanH0_exact q11EdgeS002G021082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082P00AtanDown = N3.frac (91186654353) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G021082P00AtanUp = N3.frac (45593327177) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G021082P00AtanH0 = N3.frac (991896267718636491155295606388390238140829684892934237416951773263075655706493427452458458810390617063884230948700387097597) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3f785851ed48e85d
  have hBridge7 : q11EdgeS002G021082P00AtanP6 = N3.frac (330502980501573894266210685387660028096768811621807061434658179336615362072863962509811336979500435494697725234493075734162769819841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6e9fb6011e199574
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (91186654353 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 91186654353 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G021082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (91186654353 : Int) * (991896267718636491155295606388390238140829684892934237416951773263075655706493427452458458810390617063884230948700387097597 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (90447702118490057575430682105277679317427193812973900119299220891410506754596848186773610823634176763118795087126367472825878515889741 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G021082P00AtanDown * q11EdgeS002G021082P00AtanH0) = N3.frac (90447702118490057575430682105277679317427193812973900119299220891410506754596848186773610823634176763118795087126367472825878515889741) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (91186654353 : Int) * (330502980501573894266210685387660028096768811621807061434658179336615362072863962509811336979500435494697725234493075734162769819841 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (30137461045633317268941122335519782793534326061508289868296811693872231858248191750172116756390513258067974035173085970142952205402941348417873 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G021082P00AtanDown * q11EdgeS002G021082P00AtanP6) = N3.frac (30137461045633317268941122335519782793534326061508289868296811693872231858248191750172116756390513258067974035173085970142952205402941348417873) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (30137461045633317268941122335519782793534326061508289868296811693872231858248191750172116756390513258067974035173085970142952205402941348417873 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (30137461045633317268941122335519782793534326061508289868296811693872231858248191750172116756390513258067974035173085970142952205402941348417873 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G021082P00AtanDown * q11EdgeS002G021082P00AtanP6) / (13 : Rat)) = N3.frac (30137461045633317268941122335519782793534326061508289868296811693872231858248191750172116756390513258067974035173085970142952205402941348417873) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((90447702118490057575430682105277679317427193812973900119299220891410506754596848186773610823634176763118795087126367472825878515889741 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (30137461045633317268941122335519782793534326061508289868296811693872231858248191750172116756390513258067974035173085970142952205402941348417873 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1421479311406108914341097101695261563209160830971988649944894249012537846310782797366171793854981133970442924945355138102472170609285949289965631513212399744303 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G021082P00AtanDown * q11EdgeS002G021082P00AtanH0) - ((q11EdgeS002G021082P00AtanDown * q11EdgeS002G021082P00AtanP6) / (13 : Rat))) = N3.frac (1421479311406108914341097101695261563209160830971988649944894249012537846310782797366171793854981133970442924945355138102472170609285949289965631513212399744303) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((90447702118490057575430682105277679317427193812973900119299220891410506754596848186773610823634176763118795087126367472825878515889741 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (30137461045633317268941122335519782793534326061508289868296811693872231858248191750172116756390513258067974035173085970142952205402941348417873 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1421479311406132120186102239349558647873359181204739671375961610395736434855787078984702644962628766500345345640563850442479253885482959363163791778050681506513 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G021082P00AtanDown * q11EdgeS002G021082P00AtanH0) + ((q11EdgeS002G021082P00AtanDown * q11EdgeS002G021082P00AtanP6) / (13 : Rat))) = N3.frac (1421479311406132120186102239349558647873359181204739671375961610395736434855787078984702644962628766500345345640563850442479253885482959363163791778050681506513) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((45593327177 : Int) * 1099511627776 - (91186654353 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G021082P00AtanUp - q11EdgeS002G021082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1421479311406132120186102239349558647873359181204739671375961610395736434855787078984702644962628766500345345640563850442479253885482959363163791778050681506513 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1421479311421756471680433780467623542008473978565011405079999791005786515438712064537495571891330898546178122956218784232741894033074676481438629646008663837393 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G021082P00AtanDown * q11EdgeS002G021082P00AtanH0) + ((q11EdgeS002G021082P00AtanDown * q11EdgeS002G021082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G021082P00AtanUp - q11EdgeS002G021082P00AtanDown)) = N3.frac (1421479311421756471680433780467623542008473978565011405079999791005786515438712064537495571891330898546178122956218784232741894033074676481438629646008663837393) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G021082P00AtanSeries.lo = N3.frac (1421479311406108914341097101695261563209160830971988649944894249012537846310782797366171793854981133970442924945355138102472170609285949289965631513212399744303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3192b1e935dbc405
  have hBridge52 : q11EdgeS002G021082P00AtanSeries.hi = N3.frac (1421479311421756471680433780467623542008473978565011405079999791005786515438712064537495571891330898546178122956218784232741894033074676481438629646008663837393) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ce72a671d55a605
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1421479311406108914341097101695261563209160830971988649944894249012537846310782797366171793854981133970442924945355138102472170609285949289965631513212399744303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1421479311406108914341097101695261563209160830971988649944894249012537846310782797366171793854981133970442924945355138102472170609285949289965631513212399744303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G021082P00AtanDown * q11EdgeS002G021082P00AtanH0) - ((q11EdgeS002G021082P00AtanDown * q11EdgeS002G021082P00AtanP6) / (13 : Rat))) = q11EdgeS002G021082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1421479311421756471680433780467623542008473978565011405079999791005786515438712064537495571891330898546178122956218784232741894033074676481438629646008663837393 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1421479311421756471680433780467623542008473978565011405079999791005786515438712064537495571891330898546178122956218784232741894033074676481438629646008663837393 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G021082P00AtanDown * q11EdgeS002G021082P00AtanH0) + ((q11EdgeS002G021082P00AtanDown * q11EdgeS002G021082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G021082P00AtanUp - q11EdgeS002G021082P00AtanDown)) = q11EdgeS002G021082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7fc7a6685c096a46 : q11EdgeS002G021082P00AtanShifted.lo = N3.frac (1421479311406108914341097101695261563209160830971988649944894249012537846310782797366171793854981133970442924945355138102472170609285949289965631513212399744303) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G021082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_be0c03815cf29153 : q11EdgeS002G021082P00AtanShifted.hi = N3.frac (1421479311421756471680433780467623542008473978565011405079999791005786515438712064537495571891330898546178122956218784232741894033074676481438629646008663837393) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G021082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P00AtanShifted_exact : atanS q11EdgeS002G021082P00AtanReduced = q11EdgeS002G021082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G021082P00AtanReduced q11EdgeS002G021082P00AtanRatio q11EdgeS002G021082P00AtanIndex q11EdgeS002G021082P00AtanSeries q11EdgeS002G021082P00AtanShifted
    q11EdgeS002G021082P00AtanIndex_exact q11EdgeS002G021082P00AtanRatio_exact q11EdgeS002G021082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082P00AtanSeries.lo = N3.frac (1421479311406108914341097101695261563209160830971988649944894249012537846310782797366171793854981133970442924945355138102472170609285949289965631513212399744303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3192b1e935dbc405
  have hBridge5 : q11EdgeS002G021082P00AtanSeries.hi = N3.frac (1421479311421756471680433780467623542008473978565011405079999791005786515438712064537495571891330898546178122956218784232741894033074676481438629646008663837393) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ce72a671d55a605
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1421479311406108914341097101695261563209160830971988649944894249012537846310782797366171793854981133970442924945355138102472170609285949289965631513212399744303 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1421479311406108914341097101695261563209160830971988649944894249012537846310782797366171793854981133970442924945355138102472170609285949289965631513212399744303 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G021082P00AtanSeries.lo) = N3.frac (1421479311406108914341097101695261563209160830971988649944894249012537846310782797366171793854981133970442924945355138102472170609285949289965631513212399744303) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1421479311421756471680433780467623542008473978565011405079999791005786515438712064537495571891330898546178122956218784232741894033074676481438629646008663837393 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1421479311421756471680433780467623542008473978565011405079999791005786515438712064537495571891330898546178122956218784232741894033074676481438629646008663837393 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G021082P00AtanSeries.hi) = N3.frac (1421479311421756471680433780467623542008473978565011405079999791005786515438712064537495571891330898546178122956218784232741894033074676481438629646008663837393) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G021082P00AtanShifted.lo = N3.frac (1421479311406108914341097101695261563209160830971988649944894249012537846310782797366171793854981133970442924945355138102472170609285949289965631513212399744303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7fc7a6685c096a46
  have hBridge17 : q11EdgeS002G021082P00AtanShifted.hi = N3.frac (1421479311421756471680433780467623542008473978565011405079999791005786515438712064537495571891330898546178122956218784232741894033074676481438629646008663837393) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be0c03815cf29153
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1421479311406108914341097101695261563209160830971988649944894249012537846310782797366171793854981133970442924945355138102472170609285949289965631513212399744303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1421479311406108914341097101695261563209160830971988649944894249012537846310782797366171793854981133970442924945355138102472170609285949289965631513212399744303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G021082P00AtanSeries.lo) = q11EdgeS002G021082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1421479311421756471680433780467623542008473978565011405079999791005786515438712064537495571891330898546178122956218784232741894033074676481438629646008663837393 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1421479311421756471680433780467623542008473978565011405079999791005786515438712064537495571891330898546178122956218784232741894033074676481438629646008663837393 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G021082P00AtanSeries.hi) = q11EdgeS002G021082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G021082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b7b336bf8337e916 : q11EdgeS002G021082P00AtanPositive.lo = N3.frac (487584611087006742781129310385634673745168269720988243056228201740431432536899500147543495506989357646961918488331432353440026287505612539509762194418172756121850399293999923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G021082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_998986c14d68b682 : q11EdgeS002G021082P00AtanPositive.hi = N3.frac (487584611087305196253748032528707683862852141588006536203624086276913133015700798121259904944523936655596842909921094833783332705353715708524931090285381591700670294637638861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G021082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P00AtanPositive_exact : atanP q11EdgeS002G021082P00AtanMagnitude = q11EdgeS002G021082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G021082P00AtanMagnitude q11EdgeS002G021082P00AtanReduced q11EdgeS002G021082P00AtanShifted q11EdgeS002G021082P00AtanPositive
    q11EdgeS002G021082P00AtanReduced_exact q11EdgeS002G021082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082P00AtanMagnitude = N3.frac (10769823675553317832671) (893182176650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (893182176650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 893182176649999999999 rfl
  have hInt7 : (1 : Int) * 893182176650000000000 < (10769823675553317832671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9876641498903317832670 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G021082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G021082P00AtanShifted.lo = N3.frac (1421479311406108914341097101695261563209160830971988649944894249012537846310782797366171793854981133970442924945355138102472170609285949289965631513212399744303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7fc7a6685c096a46
  have hBridge24 : q11EdgeS002G021082P00AtanShifted.hi = N3.frac (1421479311421756471680433780467623542008473978565011405079999791005786515438712064537495571891330898546178122956218784232741894033074676481438629646008663837393) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be0c03815cf29153
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1421479311421756471680433780467623542008473978565011405079999791005786515438712064537495571891330898546178122956218784232741894033074676481438629646008663837393 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (487584611087006742781129310385634673745168269720988243056228201740431432536899500147543495506989357646961918488331432353440026287505612539509762194418172756121850399293999923 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G021082P00AtanShifted.hi) = N3.frac (487584611087006742781129310385634673745168269720988243056228201740431432536899500147543495506989357646961918488331432353440026287505612539509762194418172756121850399293999923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1421479311406108914341097101695261563209160830971988649944894249012537846310782797366171793854981133970442924945355138102472170609285949289965631513212399744303 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (487584611087305196253748032528707683862852141588006536203624086276913133015700798121259904944523936655596842909921094833783332705353715708524931090285381591700670294637638861 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G021082P00AtanShifted.lo) = N3.frac (487584611087305196253748032528707683862852141588006536203624086276913133015700798121259904944523936655596842909921094833783332705353715708524931090285381591700670294637638861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G021082P00AtanPositive.lo = N3.frac (487584611087006742781129310385634673745168269720988243056228201740431432536899500147543495506989357646961918488331432353440026287505612539509762194418172756121850399293999923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b7b336bf8337e916
  have hBridge46 : q11EdgeS002G021082P00AtanPositive.hi = N3.frac (487584611087305196253748032528707683862852141588006536203624086276913133015700798121259904944523936655596842909921094833783332705353715708524931090285381591700670294637638861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_998986c14d68b682
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (487584611087006742781129310385634673745168269720988243056228201740431432536899500147543495506989357646961918488331432353440026287505612539509762194418172756121850399293999923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (487584611087006742781129310385634673745168269720988243056228201740431432536899500147543495506989357646961918488331432353440026287505612539509762194418172756121850399293999923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G021082P00AtanShifted.hi) = q11EdgeS002G021082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (487584611087305196253748032528707683862852141588006536203624086276913133015700798121259904944523936655596842909921094833783332705353715708524931090285381591700670294637638861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (487584611087305196253748032528707683862852141588006536203624086276913133015700798121259904944523936655596842909921094833783332705353715708524931090285381591700670294637638861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G021082P00AtanShifted.lo) = q11EdgeS002G021082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G021082P00AtanValue_exact : atanI q11EdgeS002G021082P00AtanArgument = q11EdgeS002G021082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G021082P00AtanArgument q11EdgeS002G021082P00AtanMagnitude q11EdgeS002G021082P00AtanPositive q11EdgeS002G021082P00AtanValue
    q11EdgeS002G021082P00AtanMagnitude_exact q11EdgeS002G021082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082P00AtanArgument = N3.frac (10769823675553317832671) (893182176650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (893182176650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 893182176649999999999 rfl
  have hInt7 : (0 : Int) * 893182176650000000000 ≤ (10769823675553317832671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10769823675553317832671 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G021082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G021082P00AtanPositive.lo = N3.frac (487584611087006742781129310385634673745168269720988243056228201740431432536899500147543495506989357646961918488331432353440026287505612539509762194418172756121850399293999923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b7b336bf8337e916
  have hBridge10 : q11EdgeS002G021082P00AtanPositive.hi = N3.frac (487584611087305196253748032528707683862852141588006536203624086276913133015700798121259904944523936655596842909921094833783332705353715708524931090285381591700670294637638861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_998986c14d68b682
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1636130374245 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (487584611087006742781129310385634673745168269720988243056228201740431432536899500147543495506989357646961918488331432353440026287505612539509762194418172756121850399293999923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 49697266150175761806061611294621317774020722163426600162785932099699814992092719146424169676851642324405223183630436394668634515080901944560595460397889528901416527748661248 rfl
  have hInt13 : (487584611087006742781129310385634673745168269720988243056228201740431432536899500147543495506989357646961918488331432353440026287505612539509762194418172756121850399293999923 : Int) * 1099511627776 < ((1636130374245 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 277969133700228039382258677357821357362865146645484185264491533846723178028015203797391166564971363806398533897538326713354012865162225900077590151298648071098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS002G021082P00AtanPositive.lo) = N3.frac (1636130374245) 1099511627776 := root129_rdn_cert (1636130374245 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1636130374247 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (487584611087305196253748032528707683862852141588006536203624086276913133015700798121259904944523936655596842909921094833783332705353715708524931090285381591700670294637638861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 50183929794182989561001839948889922124630559416911116925850215636570538314524601068342391506094746698386537399164116080761521612690173630441835797699158207319828135344603135 rfl
  have hInt17 : (487584611087305196253748032528707683862852141588006536203624086276913133015700798121259904944523936655596842909921094833783332705353715708524931090285381591700670294637638861 : Int) * 1099511627776 ≤ (1636130374247 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 277482470056220811627318448703552753012255309391999668501427250309852454705583321875472944735728259432417219682004647027261125767552954214196349813997379392680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS002G021082P00AtanPositive.hi) = N3.frac (1636130374247) 1099511627776 := root129_rup_cert (1636130374247 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G021082P00AtanValue.lo = N3.frac (1636130374245) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G021082P00AtanValue.hi = N3.frac (1636130374247) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1636130374245 : Int) * 1099511627776 = (1636130374245 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G021082P00AtanPositive.lo) = q11EdgeS002G021082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1636130374247 : Int) * 1099511627776 = (1636130374247 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G021082P00AtanPositive.hi) = q11EdgeS002G021082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G021082P00 : EV := ⟨⟨((-65864189505 : Rat) / 274877906944), ((-1029127961 : Rat) / 4294967296)⟩, ⟨((1681528783499 : Rat) / 2199023255552), ((1681528783501 : Rat) / 2199023255552)⟩, ⟨((1636130374245 : Rat) / 1099511627776), ((1636130374247 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G021082P00AtU_exact : edge q11EdgeS002G021082P00U q11EdgeS002G021082Y = q11EdgeS002G021082P00 := by
  refine q11Edge082_exact q11EdgeS002G021082P00U q11EdgeS002G021082Y q11EdgeS002G021082P00LogArgument q11EdgeS002G021082P00AtanArgument q11EdgeS002G021082P00LogValue q11EdgeS002G021082P00AtanValue q11EdgeS002G021082P00
    q11EdgeS002G021082P00LogArgument_exact q11EdgeS002G021082P00AtanArgument_exact q11EdgeS002G021082P00LogValue_exact q11EdgeS002G021082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082P00U = N3.frac (10769823675553317832671) (5030425598317546645000) := rfl
  have hBridge5 : q11EdgeS002G021082Y = N3.frac (178636435330000000) (1006085119663509329) := rfl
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
  have hInt17 : 0 < (5030425598317546645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5030425598317546644999 rfl
  have hInt18 : (0 : Int) * 5030425598317546645000 ≤ (10769823675553317832671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10769823675553317832671 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G021082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006085119663509329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006085119663509328 rfl
  have hInt22 : (0 : Int) * 1006085119663509329 ≤ (178636435330000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178636435330000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G021082P00LogValue.lo = N3.frac (1681528783499) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G021082P00LogValue.hi = N3.frac (1681528783501) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1681528783499 : Int) * (2199023255552 : Int) = (1681528783499 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P00LogValue.lo) = N3.frac (1681528783499) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1681528783501 : Int) * (2199023255552 : Int) = (1681528783501 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P00LogValue.hi) = N3.frac (1681528783501) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G021082P00AtanValue.lo = N3.frac (1636130374245) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G021082P00AtanValue.hi = N3.frac (1636130374247) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1681528783499 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-517494472053 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P00LogValue.lo) - (1 : Rat)) = N3.frac (-517494472053) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11062022876024368877173515223040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10769823675553317832671 : Int) * (-517494472053 : Int) * (11062022876024368877173515223040000 : Int) = (-5573324217084364174470589339843563 : Int) * 5030425598317546645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G021082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P00LogValue.lo) - (1 : Rat))) = N3.frac (-5573324217084364174470589339843563) (11062022876024368877173515223040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8642205371894038185291808768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (178636435330000000 : Int) * (1636130374245 : Int) * (8642205371894038185291808768 : Int) = (2283378888986450313092578125 : Int) * 1006085119663509329 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G021082Y * q11EdgeS002G021082P00AtanValue.lo) = N3.frac (2283378888986450313092578125) (8642205371894038185291808768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11062022876024368877173515223040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8642205371894038185291808768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11062022876024368877173515223040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5573324217084364174470589339843563 : Int) * 8642205371894038185291808768 + (2283378888986450313092578125 : Int) * 11062022876024368877173515223040000) * (11062022876024368877173515223040000 : Int) = (-2650599239181707773712089339843563 : Int) * 11062022876024368877173515223040000 * 8642205371894038185291808768 := rfl
  have hBridge57 : ((q11EdgeS002G021082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082P00AtanValue.lo)) = N3.frac (-2650599239181707773712089339843563) (11062022876024368877173515223040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1681528783501 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-517494472051 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P00LogValue.hi) - (1 : Rat)) = N3.frac (-517494472051) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11062022876024368877173515223040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10769823675553317832671 : Int) * (-517494472051 : Int) * (11062022876024368877173515223040000 : Int) = (-5573324217062824527119482704178221 : Int) * 5030425598317546645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G021082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P00LogValue.hi) - (1 : Rat))) = N3.frac (-5573324217062824527119482704178221) (11062022876024368877173515223040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8642205371894038185291808768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (178636435330000000 : Int) * (1636130374247 : Int) * (8642205371894038185291808768 : Int) = (2283378888989241507394609375 : Int) * 1006085119663509329 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G021082Y * q11EdgeS002G021082P00AtanValue.hi) = N3.frac (2283378888989241507394609375) (8642205371894038185291808768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11062022876024368877173515223040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8642205371894038185291808768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11062022876024368877173515223040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5573324217062824527119482704178221 : Int) * 8642205371894038185291808768 + (2283378888989241507394609375 : Int) * 11062022876024368877173515223040000) * (11062022876024368877173515223040000 : Int) = (-2650599239156595397654382704178221 : Int) * 11062022876024368877173515223040000 * 8642205371894038185291808768 := rfl
  have hBridge77 : ((q11EdgeS002G021082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082P00AtanValue.hi)) = N3.frac (-2650599239156595397654382704178221) (11062022876024368877173515223040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11062022876024368877173515223040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-263456758020 : Int) * 11062022876024368877173515223040000 ≤ (-2650599239181707773712089339843563 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5949938378989489647902401455194112 rfl
  have hInt80 : (-2650599239181707773712089339843563 : Int) * 1099511627776 < ((-263456758020 : Int)+1) * 11062022876024368877173515223040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5112084497034879229271113767845887 rfl
  have hBridge81 : (rdn ((q11EdgeS002G021082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082P00AtanValue.lo))) = N3.frac (-263456758020) 1099511627776 := root129_rdn_cert (-263456758020 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11062022876024368877173515223040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-263456758016 : Int)-1) * 11062022876024368877173515223040000 < (-2650599239156595397654382704178221 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 375219227448455706258614993813503 rfl
  have hInt84 : (-2650599239156595397654382704178221 : Int) * 1099511627776 ≤ (-263456758016 : Int) * 11062022876024368877173515223040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10686803648575913170914900229226496 rfl
  have hBridge85 : (rup ((q11EdgeS002G021082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082P00AtanValue.hi))) = N3.frac (-263456758016) 1099511627776 := root129_rup_cert (-263456758016 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G021082P00.g.lo = N3.frac (-65864189505) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-263456758020 : Int) * 274877906944 = (-65864189505 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G021082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082P00AtanValue.lo))) = q11EdgeS002G021082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G021082P00.g.hi = N3.frac (-1029127961) (4294967296) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-263456758016 : Int) * 4294967296 = (-1029127961 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G021082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082P00AtanValue.hi))) = q11EdgeS002G021082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G021082P00.l.lo = N3.frac (1681528783499) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1681528783499 : Int) * 2199023255552 = (1681528783499 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P00LogValue.lo) = q11EdgeS002G021082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G021082P00.l.hi = N3.frac (1681528783501) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1681528783501 : Int) * 2199023255552 = (1681528783501 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P00LogValue.hi) = q11EdgeS002G021082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G021082P00.a.lo = N3.frac (1636130374245) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1636130374245 : Int) * 1099511627776 = (1636130374245 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G021082P00AtanValue.lo = q11EdgeS002G021082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G021082P00.a.hi = N3.frac (1636130374247) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1636130374247 : Int) * 1099511627776 = (1636130374247 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G021082P00AtanValue.hi = q11EdgeS002G021082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G021082P00_exact : edge (q11EdgeS002G021082X - pinnedEdge 0) q11EdgeS002G021082Y = q11EdgeS002G021082P00 := by
  rw [q11EdgeS002G021082P00U_exact]
  exact q11EdgeS002G021082P00AtU_exact

end Li2Lean.P0.Q11Data
end
