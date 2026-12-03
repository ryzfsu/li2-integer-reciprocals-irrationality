/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G028.Coordinates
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
def q11EdgeS003G028082P07U : Rat := ((31039856648466780227 : Rat) / 25780382176547380625)
def q11EdgeS003G028082P07LogArgument : Rat := ((1065782755058170346957682181972318171529 : Rat) / 664628105168841858392775105548625390625)
def q11EdgeS003G028082P07AtanArgument : Rat := ((31039856648466780227 : Rat) / 10114843266250000000)
theorem q11EdgeS003G028082P07U_exact : q11EdgeS003G028082X - pinnedEdge 7 = q11EdgeS003G028082P07U := by
  have hBridge1 : q11EdgeS003G028082X = N3.frac (480342292776660667441) (206243057412379045000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25780382176547380625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((480342292776660667441 : Int) * 32 - (36 : Int) * 206243057412379045000) * (25780382176547380625 : Int) = (31039856648466780227 : Int) * 206243057412379045000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G028082X - pinnedEdge 7) = N3.frac (31039856648466780227) (25780382176547380625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G028082P07U = N3.frac (31039856648466780227) (25780382176547380625) := rfl
  have hInt9 : (25780382176547380625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (25780382176547380625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (31039856648466780227 : Int) * 25780382176547380625 = (31039856648466780227 : Int) * 25780382176547380625 := rfl
  have hBridge12 : (q11EdgeS003G028082X - pinnedEdge 7) = q11EdgeS003G028082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G028082P07LogArgument_exact : q11EdgeS003G028082P07U ^ 2 + q11EdgeS003G028082Y ^ 2 = q11EdgeS003G028082P07LogArgument := by
  have hBridge1 : q11EdgeS003G028082P07U = N3.frac (31039856648466780227) (25780382176547380625) := rfl
  have hInt2 : (25780382176547380625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (25780382176547380625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (664628105168841858392775105548625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31039856648466780227 : Int) * (31039856648466780227 : Int) * (664628105168841858392775105548625390625 : Int) = (963472700757367378568619681972318171529 : Int) * 25780382176547380625 * 25780382176547380625 := rfl
  have hBridge6 : (q11EdgeS003G028082P07U * q11EdgeS003G028082P07U) = N3.frac (963472700757367378568619681972318171529) (664628105168841858392775105548625390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P07U ^ 2) = (q11EdgeS003G028082P07U * q11EdgeS003G028082P07U) := pow_two q11EdgeS003G028082P07U
  have hBridge8 : (q11EdgeS003G028082P07U ^ 2) = N3.frac (963472700757367378568619681972318171529) (664628105168841858392775105548625390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082Y = N3.frac (16183749226000000) (41248611482475809) := rfl
  have hInt10 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1701447949232235157485504270204481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16183749226000000 : Int) * (16183749226000000 : Int) * (1701447949232235157485504270204481 : Int) = (261913739010055599076000000000000 : Int) * 41248611482475809 * 41248611482475809 := rfl
  have hBridge14 : (q11EdgeS003G028082Y * q11EdgeS003G028082Y) = N3.frac (261913739010055599076000000000000) (1701447949232235157485504270204481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G028082Y ^ 2) = (q11EdgeS003G028082Y * q11EdgeS003G028082Y) := pow_two q11EdgeS003G028082Y
  have hBridge16 : (q11EdgeS003G028082Y ^ 2) = N3.frac (261913739010055599076000000000000) (1701447949232235157485504270204481) := hBridge15.trans hBridge14
  have hInt17 : (664628105168841858392775105548625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1701447949232235157485504270204481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (664628105168841858392775105548625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((963472700757367378568619681972318171529 : Int) * 1701447949232235157485504270204481 + (261913739010055599076000000000000 : Int) * 664628105168841858392775105548625390625) * (664628105168841858392775105548625390625 : Int) = (1065782755058170346957682181972318171529 : Int) * 664628105168841858392775105548625390625 * 1701447949232235157485504270204481 := rfl
  have hBridge21 : ((q11EdgeS003G028082P07U ^ 2) + (q11EdgeS003G028082Y ^ 2)) = N3.frac (1065782755058170346957682181972318171529) (664628105168841858392775105548625390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G028082P07LogArgument = N3.frac (1065782755058170346957682181972318171529) (664628105168841858392775105548625390625) := rfl
  have hInt23 : (664628105168841858392775105548625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (664628105168841858392775105548625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1065782755058170346957682181972318171529 : Int) * 664628105168841858392775105548625390625 = (1065782755058170346957682181972318171529 : Int) * 664628105168841858392775105548625390625 := rfl
  have hBridge26 : ((q11EdgeS003G028082P07U ^ 2) + (q11EdgeS003G028082Y ^ 2)) = q11EdgeS003G028082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G028082P07AtanArgument_exact : q11EdgeS003G028082P07U / q11EdgeS003G028082Y = q11EdgeS003G028082P07AtanArgument := by
  have hBridge1 : q11EdgeS003G028082P07U = N3.frac (31039856648466780227) (25780382176547380625) := rfl
  have hBridge2 : q11EdgeS003G028082Y = N3.frac (16183749226000000) (41248611482475809) := rfl
  have hInt3 : (25780382176547380625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10114843266250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (16183749226000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31039856648466780227 : Int) * 41248611482475809 * (10114843266250000000 : Int) = (31039856648466780227 : Int) * 25780382176547380625 * (16183749226000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G028082P07U / q11EdgeS003G028082Y) = N3.frac (31039856648466780227) (10114843266250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G028082P07AtanArgument = N3.frac (31039856648466780227) (10114843266250000000) := rfl
  have hInt10 : (10114843266250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10114843266250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (31039856648466780227 : Int) * 10114843266250000000 = (31039856648466780227 : Int) * 10114843266250000000 := rfl
  have hBridge13 : (q11EdgeS003G028082P07U / q11EdgeS003G028082Y) = q11EdgeS003G028082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G028082P07LogK : Int := 1
def q11EdgeS003G028082P07LogDown : Rat := ((220394029901 : Rat) / 274877906944)
def q11EdgeS003G028082P07LogUp : Rat := ((881576119605 : Rat) / 1099511627776)
def q11EdgeS003G028082P07LogY : Rat := ((-54483877043 : Rat) / 495271936845)
theorem q11EdgeS003G028082P07LogK_exact : logRed q11EdgeS003G028082P07LogArgument = q11EdgeS003G028082P07LogK := by
  have hBridge1 : q11EdgeS003G028082P07LogArgument = N3.frac (1065782755058170346957682181972318171529) (664628105168841858392775105548625390625) := rfl
  have hInt2 : (664628105168841858392775105548625390625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (210862398342260936466714896374548069319 : Int) * 1065782755058170346957682181972318171529 + (-338134222876862876708392186484137104574 : Int) * 664628105168841858392775105548625390625 = 1 := rfl
  have hBridge4 : q11EdgeS003G028082P07LogArgument.num = (1065782755058170346957682181972318171529 : Int) ∧ q11EdgeS003G028082P07LogArgument.den = (664628105168841858392775105548625390625 : Nat) := N3.canonical hInt2 (210862398342260936466714896374548069319) (-338134222876862876708392186484137104574) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 1065782755058170346957682181972318171529 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1065782755058170346957682181972318171529 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1065782755058170346957682181972318171529 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 664628105168841858392775105548625390625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (664628105168841858392775105548625390625 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 664628105168841858392775105548625390625 = 128 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (664628105168841858392775105548625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1329256210337683716785550211097250781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1065782755058170346957682181972318171529 : Int) * 1 * (1329256210337683716785550211097250781250 : Int) = (1065782755058170346957682181972318171529 : Int) * 664628105168841858392775105548625390625 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G028082P07LogArgument / pow2z (1 : Int)) = N3.frac (1065782755058170346957682181972318171529) (1329256210337683716785550211097250781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1329256210337683716785550211097250781250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1329256210337683716785550211097250781249 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1065782755058170346957682181972318171529 : Int) * 3 ≤ (4 : Int) * 1329256210337683716785550211097250781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2119676576176223826269154298472048610413 rfl
  have hBridge42 : (q11EdgeS003G028082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1329256210337683716785550211097250781250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1329256210337683716785550211097250781249 rfl
  have hInt45 : (2 : Int) * 1329256210337683716785550211097250781250 ≤ (1065782755058170346957682181972318171529 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 538835844499143607301946123722452952087 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G028082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (129 : Int) - 128 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G028082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G028082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1065782755058170346957682181972318171529 : Int) - (Nat.log2 664628105168841858392775105548625390625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G028082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G028082P07LogDown_exact : rdn (q11EdgeS003G028082P07LogArgument / pow2z q11EdgeS003G028082P07LogK) = q11EdgeS003G028082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G028082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G028082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G028082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P07LogArgument = N3.frac (1065782755058170346957682181972318171529) (664628105168841858392775105548625390625) := rfl
  have hInt10 : (664628105168841858392775105548625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1329256210337683716785550211097250781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1065782755058170346957682181972318171529 : Int) * 1 * (1329256210337683716785550211097250781250 : Int) = (1065782755058170346957682181972318171529 : Int) * 664628105168841858392775105548625390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P07LogArgument / pow2z q11EdgeS003G028082P07LogK) = N3.frac (1065782755058170346957682181972318171529) (1329256210337683716785550211097250781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1329256210337683716785550211097250781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (881576119604 : Int) * 1329256210337683716785550211097250781250 ≤ (1065782755058170346957682181972318171529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 585134214474349971237592143202328164504 rfl
  have hInt18 : (1065782755058170346957682181972318171529 : Int) * 1099511627776 < ((881576119604 : Int)+1) * 1329256210337683716785550211097250781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 744121995863333745547958067894922616745 rfl
  have hBridge19 : (rdn (q11EdgeS003G028082P07LogArgument / pow2z q11EdgeS003G028082P07LogK)) = N3.frac (881576119604) 1099511627776 := root129_rdn_cert (881576119604 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G028082P07LogDown = N3.frac (220394029901) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (881576119604 : Int) * 274877906944 = (220394029901 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G028082P07LogArgument / pow2z q11EdgeS003G028082P07LogK)) = q11EdgeS003G028082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G028082P07LogUp_exact : rup (q11EdgeS003G028082P07LogArgument / pow2z q11EdgeS003G028082P07LogK) = q11EdgeS003G028082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G028082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G028082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G028082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P07LogArgument = N3.frac (1065782755058170346957682181972318171529) (664628105168841858392775105548625390625) := rfl
  have hInt10 : (664628105168841858392775105548625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1329256210337683716785550211097250781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1065782755058170346957682181972318171529 : Int) * 1 * (1329256210337683716785550211097250781250 : Int) = (1065782755058170346957682181972318171529 : Int) * 664628105168841858392775105548625390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P07LogArgument / pow2z q11EdgeS003G028082P07LogK) = N3.frac (1065782755058170346957682181972318171529) (1329256210337683716785550211097250781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1329256210337683716785550211097250781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((881576119605 : Int)-1) * 1329256210337683716785550211097250781250 < (1065782755058170346957682181972318171529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 585134214474349971237592143202328164503 rfl
  have hInt18 : (1065782755058170346957682181972318171529 : Int) * 1099511627776 ≤ (881576119605 : Int) * 1329256210337683716785550211097250781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 744121995863333745547958067894922616746 rfl
  have hBridge19 : (rup (q11EdgeS003G028082P07LogArgument / pow2z q11EdgeS003G028082P07LogK)) = N3.frac (881576119605) 1099511627776 := root129_rup_cert (881576119605 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G028082P07LogUp = N3.frac (881576119605) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (881576119605 : Int) * 1099511627776 = (881576119605 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G028082P07LogArgument / pow2z q11EdgeS003G028082P07LogK)) = q11EdgeS003G028082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G028082P07LogY_exact : logCoordinate q11EdgeS003G028082P07LogDown = q11EdgeS003G028082P07LogY := by
  have hBridge1 : q11EdgeS003G028082P07LogDown = N3.frac (220394029901) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((220394029901 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-54483877043 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G028082P07LogDown - (1 : Rat)) = N3.frac (-54483877043) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((220394029901 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (495271936845 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G028082P07LogDown + (1 : Rat)) = N3.frac (495271936845) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (495271936845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (495271936845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-54483877043 : Int) * 274877906944 * (495271936845 : Int) = (-54483877043 : Int) * 274877906944 * (495271936845 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G028082P07LogDown - (1 : Rat)) / (q11EdgeS003G028082P07LogDown + (1 : Rat))) = N3.frac (-54483877043) (495271936845) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G028082P07LogDown = ((q11EdgeS003G028082P07LogDown - (1 : Rat)) / (q11EdgeS003G028082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G028082P07LogDown = N3.frac (-54483877043) (495271936845) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G028082P07LogY = N3.frac (-54483877043) (495271936845) := rfl
  have hInt23 : (495271936845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (495271936845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-54483877043 : Int) * 495271936845 = (-54483877043 : Int) * 495271936845 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G028082P07LogDown = q11EdgeS003G028082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G028082P07LogH0 : Rat := ((9808239381349142333966940594722815998036855171326681270411033595814015953996011307783577166110946593705671366629634724 : Rat) / 9768545225942542506317089050587903501070602468110139508727667447441321504896912203441701710229896557269697214951171875)
def q11EdgeS003G028082P07LogH1 : Rat := ((13371821092472119051541872678516751437215062483898032992665182724804329691670439859088231311001 : Rat) / 39823777264223982625384622698637400125316247847386147724218078839135961331065374123815879296875)
def q11EdgeS003G028082P07LogH2 : Rat := ((32753547246709534533607674961086650422695697110645471008134539233077024 : Rat) / 162351015315845073664566647387442921943903884876636694099349023626421875)
def q11EdgeS003G028082P07LogH3 : Rat := ((95450518875795430606194237689553327301530751201 : Rat) / 661862183469084301541965246057802053677780706875)
def q11EdgeS003G028082P07LogH4 : Rat := ((302772626822989448434324 : Rat) / 2698237205688174354094275)
def q11EdgeS003G028082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G028082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G028082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G028082P07LogP1 : Rat := ((2968492857636742423849 : Rat) / 245294291426197668554025)
def q11EdgeS003G028082P07LogP2 : Rat := ((8811949845840353123294686807515099563974801 : Rat) / 60169289406280391049269567823436550334343700625)
def q11EdgeS003G028082P07LogP3 : Rat := ((26158210179230281712534126432181443397823499501528334829497429049 : Rat) / 14759183210531370333142422489767538358536716806966972190849911238765625)
def q11EdgeS003G028082P07LogP4 : Rat := ((77650460085605823174829955977443587962945898402719455968162026231107844108174162989601 : Rat) / 3620343387656725693216783881694309102301477077035104338565279894466905575551397647619625390625)
def q11EdgeS003G028082P07LogP5 : Rat := ((230504836156327836779986466392595866645947476256109826163815478212008383987739265048539984075892328921394249 : Rat) / 888049565994776591483371731871627591006418406191830864429787949767392864081537473040154700929990596115427019541015625)
def q11EdgeS003G028082P07LogP6 : Rat := ((684251959780786726914748505513450821770457702618678491519257705545479924426414450993683320933017322403328886522333530900789044401 : Rat) / 217833489042031088298697851530350786949341357797746935740787986979365116104417350620588426282039686307472156429619467719717619227773681640625)
theorem q11EdgeS003G028082P07LogH6_exact : hsum (q11EdgeS003G028082P07LogY ^ 2) 6 0 = q11EdgeS003G028082P07LogH6 := by
  have hBridge1 : q11EdgeS003G028082P07LogY = N3.frac (-54483877043) (495271936845) := rfl
  have hInt2 : (495271936845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (495271936845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (245294291426197668554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54483877043 : Int) * (-54483877043 : Int) * (245294291426197668554025 : Int) = (2968492857636742423849 : Int) * 495271936845 * 495271936845 := rfl
  have hBridge6 : (q11EdgeS003G028082P07LogY * q11EdgeS003G028082P07LogY) = N3.frac (2968492857636742423849) (245294291426197668554025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P07LogY ^ 2) = (q11EdgeS003G028082P07LogY * q11EdgeS003G028082P07LogY) := pow_two q11EdgeS003G028082P07LogY
  have hBridge8 : (q11EdgeS003G028082P07LogY ^ 2) = N3.frac (2968492857636742423849) (245294291426197668554025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G028082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G028082P07LogH5_exact : hsum (q11EdgeS003G028082P07LogY ^ 2) 5 1 = q11EdgeS003G028082P07LogH5 := by
  have hBridge1 : q11EdgeS003G028082P07LogY = N3.frac (-54483877043) (495271936845) := rfl
  have hInt2 : (495271936845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (495271936845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (245294291426197668554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54483877043 : Int) * (-54483877043 : Int) * (245294291426197668554025 : Int) = (2968492857636742423849 : Int) * 495271936845 * 495271936845 := rfl
  have hBridge6 : (q11EdgeS003G028082P07LogY * q11EdgeS003G028082P07LogY) = N3.frac (2968492857636742423849) (245294291426197668554025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P07LogY ^ 2) = (q11EdgeS003G028082P07LogY * q11EdgeS003G028082P07LogY) := pow_two q11EdgeS003G028082P07LogY
  have hBridge8 : (q11EdgeS003G028082P07LogY ^ 2) = N3.frac (2968492857636742423849) (245294291426197668554025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (245294291426197668554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2968492857636742423849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 245294291426197668554025 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G028082P07LogY ^ 2) * q11EdgeS003G028082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G028082P07LogY ^ 2) * q11EdgeS003G028082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G028082P07LogY ^ 2) * q11EdgeS003G028082P07LogH6)) = q11EdgeS003G028082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082P07LogY ^ 2) 5 0 q11EdgeS003G028082P07LogH6 q11EdgeS003G028082P07LogH5 q11EdgeS003G028082P07LogH6_exact hBridge32
theorem q11EdgeS003G028082P07LogH4_exact : hsum (q11EdgeS003G028082P07LogY ^ 2) 4 2 = q11EdgeS003G028082P07LogH4 := by
  have hBridge1 : q11EdgeS003G028082P07LogY = N3.frac (-54483877043) (495271936845) := rfl
  have hInt2 : (495271936845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (495271936845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (245294291426197668554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54483877043 : Int) * (-54483877043 : Int) * (245294291426197668554025 : Int) = (2968492857636742423849 : Int) * 495271936845 * 495271936845 := rfl
  have hBridge6 : (q11EdgeS003G028082P07LogY * q11EdgeS003G028082P07LogY) = N3.frac (2968492857636742423849) (245294291426197668554025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P07LogY ^ 2) = (q11EdgeS003G028082P07LogY * q11EdgeS003G028082P07LogY) := pow_two q11EdgeS003G028082P07LogY
  have hBridge8 : (q11EdgeS003G028082P07LogY ^ 2) = N3.frac (2968492857636742423849) (245294291426197668554025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P07LogH4 = N3.frac (302772626822989448434324) (2698237205688174354094275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (245294291426197668554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2698237205688174354094275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2968492857636742423849 : Int) * (1 : Int) * (2698237205688174354094275 : Int) = (2968492857636742423849 : Int) * 245294291426197668554025 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G028082P07LogY ^ 2) * q11EdgeS003G028082P07LogH5) = N3.frac (2968492857636742423849) (2698237205688174354094275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2698237205688174354094275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2698237205688174354094275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2698237205688174354094275 + (2968492857636742423849 : Int) * 9) * (2698237205688174354094275 : Int) = (302772626822989448434324 : Int) * 9 * 2698237205688174354094275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G028082P07LogY ^ 2) * q11EdgeS003G028082P07LogH5)) = N3.frac (302772626822989448434324) (2698237205688174354094275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2698237205688174354094275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2698237205688174354094275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (302772626822989448434324 : Int) * 2698237205688174354094275 = (302772626822989448434324 : Int) * 2698237205688174354094275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G028082P07LogY ^ 2) * q11EdgeS003G028082P07LogH5)) = q11EdgeS003G028082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082P07LogY ^ 2) 4 1 q11EdgeS003G028082P07LogH5 q11EdgeS003G028082P07LogH4 q11EdgeS003G028082P07LogH5_exact hBridge32
theorem q11EdgeS003G028082P07LogH3_exact : hsum (q11EdgeS003G028082P07LogY ^ 2) 3 3 = q11EdgeS003G028082P07LogH3 := by
  have hBridge1 : q11EdgeS003G028082P07LogY = N3.frac (-54483877043) (495271936845) := rfl
  have hInt2 : (495271936845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (495271936845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (245294291426197668554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54483877043 : Int) * (-54483877043 : Int) * (245294291426197668554025 : Int) = (2968492857636742423849 : Int) * 495271936845 * 495271936845 := rfl
  have hBridge6 : (q11EdgeS003G028082P07LogY * q11EdgeS003G028082P07LogY) = N3.frac (2968492857636742423849) (245294291426197668554025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P07LogY ^ 2) = (q11EdgeS003G028082P07LogY * q11EdgeS003G028082P07LogY) := pow_two q11EdgeS003G028082P07LogY
  have hBridge8 : (q11EdgeS003G028082P07LogY ^ 2) = N3.frac (2968492857636742423849) (245294291426197668554025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P07LogH3 = N3.frac (95450518875795430606194237689553327301530751201) (661862183469084301541965246057802053677780706875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082P07LogH4 = N3.frac (302772626822989448434324) (2698237205688174354094275) := rfl
  have hInt19 : (245294291426197668554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2698237205688174354094275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (661862183469084301541965246057802053677780706875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2968492857636742423849 : Int) * (302772626822989448434324 : Int) * (661862183469084301541965246057802053677780706875 : Int) = (898778380211958957342059681295891061847793076 : Int) * 245294291426197668554025 * 2698237205688174354094275 := rfl
  have hBridge23 : ((q11EdgeS003G028082P07LogY ^ 2) * q11EdgeS003G028082P07LogH4) = N3.frac (898778380211958957342059681295891061847793076) (661862183469084301541965246057802053677780706875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (661862183469084301541965246057802053677780706875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (661862183469084301541965246057802053677780706875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 661862183469084301541965246057802053677780706875 + (898778380211958957342059681295891061847793076 : Int) * 7) * (661862183469084301541965246057802053677780706875 : Int) = (95450518875795430606194237689553327301530751201 : Int) * 7 * 661862183469084301541965246057802053677780706875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G028082P07LogY ^ 2) * q11EdgeS003G028082P07LogH4)) = N3.frac (95450518875795430606194237689553327301530751201) (661862183469084301541965246057802053677780706875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (661862183469084301541965246057802053677780706875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (661862183469084301541965246057802053677780706875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (95450518875795430606194237689553327301530751201 : Int) * 661862183469084301541965246057802053677780706875 = (95450518875795430606194237689553327301530751201 : Int) * 661862183469084301541965246057802053677780706875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G028082P07LogY ^ 2) * q11EdgeS003G028082P07LogH4)) = q11EdgeS003G028082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082P07LogY ^ 2) 3 2 q11EdgeS003G028082P07LogH4 q11EdgeS003G028082P07LogH3 q11EdgeS003G028082P07LogH4_exact hBridge32
theorem q11EdgeS003G028082P07LogH2_exact : hsum (q11EdgeS003G028082P07LogY ^ 2) 2 4 = q11EdgeS003G028082P07LogH2 := by
  have hBridge1 : q11EdgeS003G028082P07LogY = N3.frac (-54483877043) (495271936845) := rfl
  have hInt2 : (495271936845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (495271936845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (245294291426197668554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54483877043 : Int) * (-54483877043 : Int) * (245294291426197668554025 : Int) = (2968492857636742423849 : Int) * 495271936845 * 495271936845 := rfl
  have hBridge6 : (q11EdgeS003G028082P07LogY * q11EdgeS003G028082P07LogY) = N3.frac (2968492857636742423849) (245294291426197668554025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P07LogY ^ 2) = (q11EdgeS003G028082P07LogY * q11EdgeS003G028082P07LogY) := pow_two q11EdgeS003G028082P07LogY
  have hBridge8 : (q11EdgeS003G028082P07LogY ^ 2) = N3.frac (2968492857636742423849) (245294291426197668554025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P07LogH2 = N3.frac (32753547246709534533607674961086650422695697110645471008134539233077024) (162351015315845073664566647387442921943903884876636694099349023626421875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082P07LogH3 = N3.frac (95450518875795430606194237689553327301530751201) (661862183469084301541965246057802053677780706875) := rfl
  have hInt19 : (245294291426197668554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (661862183469084301541965246057802053677780706875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (162351015315845073664566647387442921943903884876636694099349023626421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2968492857636742423849 : Int) * (95450518875795430606194237689553327301530751201 : Int) * (162351015315845073664566647387442921943903884876636694099349023626421875 : Int) = (283344183540519800694345483598066033914920135318132188264734507792649 : Int) * 245294291426197668554025 * 661862183469084301541965246057802053677780706875 := rfl
  have hBridge23 : ((q11EdgeS003G028082P07LogY ^ 2) * q11EdgeS003G028082P07LogH3) = N3.frac (283344183540519800694345483598066033914920135318132188264734507792649) (162351015315845073664566647387442921943903884876636694099349023626421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (162351015315845073664566647387442921943903884876636694099349023626421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (162351015315845073664566647387442921943903884876636694099349023626421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 162351015315845073664566647387442921943903884876636694099349023626421875 + (283344183540519800694345483598066033914920135318132188264734507792649 : Int) * 5) * (162351015315845073664566647387442921943903884876636694099349023626421875 : Int) = (32753547246709534533607674961086650422695697110645471008134539233077024 : Int) * 5 * 162351015315845073664566647387442921943903884876636694099349023626421875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G028082P07LogY ^ 2) * q11EdgeS003G028082P07LogH3)) = N3.frac (32753547246709534533607674961086650422695697110645471008134539233077024) (162351015315845073664566647387442921943903884876636694099349023626421875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (162351015315845073664566647387442921943903884876636694099349023626421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (162351015315845073664566647387442921943903884876636694099349023626421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32753547246709534533607674961086650422695697110645471008134539233077024 : Int) * 162351015315845073664566647387442921943903884876636694099349023626421875 = (32753547246709534533607674961086650422695697110645471008134539233077024 : Int) * 162351015315845073664566647387442921943903884876636694099349023626421875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G028082P07LogY ^ 2) * q11EdgeS003G028082P07LogH3)) = q11EdgeS003G028082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082P07LogY ^ 2) 2 3 q11EdgeS003G028082P07LogH3 q11EdgeS003G028082P07LogH2 q11EdgeS003G028082P07LogH3_exact hBridge32
theorem q11EdgeS003G028082P07LogH1_exact : hsum (q11EdgeS003G028082P07LogY ^ 2) 1 5 = q11EdgeS003G028082P07LogH1 := by
  have hBridge1 : q11EdgeS003G028082P07LogY = N3.frac (-54483877043) (495271936845) := rfl
  have hInt2 : (495271936845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (495271936845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (245294291426197668554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54483877043 : Int) * (-54483877043 : Int) * (245294291426197668554025 : Int) = (2968492857636742423849 : Int) * 495271936845 * 495271936845 := rfl
  have hBridge6 : (q11EdgeS003G028082P07LogY * q11EdgeS003G028082P07LogY) = N3.frac (2968492857636742423849) (245294291426197668554025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P07LogY ^ 2) = (q11EdgeS003G028082P07LogY * q11EdgeS003G028082P07LogY) := pow_two q11EdgeS003G028082P07LogY
  have hBridge8 : (q11EdgeS003G028082P07LogY ^ 2) = N3.frac (2968492857636742423849) (245294291426197668554025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P07LogH1 = N3.frac (13371821092472119051541872678516751437215062483898032992665182724804329691670439859088231311001) (39823777264223982625384622698637400125316247847386147724218078839135961331065374123815879296875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082P07LogH2 = N3.frac (32753547246709534533607674961086650422695697110645471008134539233077024) (162351015315845073664566647387442921943903884876636694099349023626421875) := rfl
  have hInt19 : (245294291426197668554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (162351015315845073664566647387442921943903884876636694099349023626421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39823777264223982625384622698637400125316247847386147724218078839135961331065374123815879296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2968492857636742423849 : Int) * (32753547246709534533607674961086650422695697110645471008134539233077024 : Int) * (39823777264223982625384622698637400125316247847386147724218078839135961331065374123815879296875 : Int) = (97228671064124843080331778970951395442979868102650417925823111759009247981981817816271545376 : Int) * 245294291426197668554025 * 162351015315845073664566647387442921943903884876636694099349023626421875 := rfl
  have hBridge23 : ((q11EdgeS003G028082P07LogY ^ 2) * q11EdgeS003G028082P07LogH2) = N3.frac (97228671064124843080331778970951395442979868102650417925823111759009247981981817816271545376) (39823777264223982625384622698637400125316247847386147724218078839135961331065374123815879296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39823777264223982625384622698637400125316247847386147724218078839135961331065374123815879296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39823777264223982625384622698637400125316247847386147724218078839135961331065374123815879296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39823777264223982625384622698637400125316247847386147724218078839135961331065374123815879296875 + (97228671064124843080331778970951395442979868102650417925823111759009247981981817816271545376 : Int) * 3) * (39823777264223982625384622698637400125316247847386147724218078839135961331065374123815879296875 : Int) = (13371821092472119051541872678516751437215062483898032992665182724804329691670439859088231311001 : Int) * 3 * 39823777264223982625384622698637400125316247847386147724218078839135961331065374123815879296875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G028082P07LogY ^ 2) * q11EdgeS003G028082P07LogH2)) = N3.frac (13371821092472119051541872678516751437215062483898032992665182724804329691670439859088231311001) (39823777264223982625384622698637400125316247847386147724218078839135961331065374123815879296875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39823777264223982625384622698637400125316247847386147724218078839135961331065374123815879296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39823777264223982625384622698637400125316247847386147724218078839135961331065374123815879296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13371821092472119051541872678516751437215062483898032992665182724804329691670439859088231311001 : Int) * 39823777264223982625384622698637400125316247847386147724218078839135961331065374123815879296875 = (13371821092472119051541872678516751437215062483898032992665182724804329691670439859088231311001 : Int) * 39823777264223982625384622698637400125316247847386147724218078839135961331065374123815879296875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G028082P07LogY ^ 2) * q11EdgeS003G028082P07LogH2)) = q11EdgeS003G028082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082P07LogY ^ 2) 1 4 q11EdgeS003G028082P07LogH2 q11EdgeS003G028082P07LogH1 q11EdgeS003G028082P07LogH2_exact hBridge32
theorem q11EdgeS003G028082P07LogH0_exact : hsum (q11EdgeS003G028082P07LogY ^ 2) 0 6 = q11EdgeS003G028082P07LogH0 := by
  have hBridge1 : q11EdgeS003G028082P07LogY = N3.frac (-54483877043) (495271936845) := rfl
  have hInt2 : (495271936845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (495271936845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (245294291426197668554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54483877043 : Int) * (-54483877043 : Int) * (245294291426197668554025 : Int) = (2968492857636742423849 : Int) * 495271936845 * 495271936845 := rfl
  have hBridge6 : (q11EdgeS003G028082P07LogY * q11EdgeS003G028082P07LogY) = N3.frac (2968492857636742423849) (245294291426197668554025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P07LogY ^ 2) = (q11EdgeS003G028082P07LogY * q11EdgeS003G028082P07LogY) := pow_two q11EdgeS003G028082P07LogY
  have hBridge8 : (q11EdgeS003G028082P07LogY ^ 2) = N3.frac (2968492857636742423849) (245294291426197668554025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P07LogH0 = N3.frac (9808239381349142333966940594722815998036855171326681270411033595814015953996011307783577166110946593705671366629634724) (9768545225942542506317089050587903501070602468110139508727667447441321504896912203441701710229896557269697214951171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082P07LogH1 = N3.frac (13371821092472119051541872678516751437215062483898032992665182724804329691670439859088231311001) (39823777264223982625384622698637400125316247847386147724218078839135961331065374123815879296875) := rfl
  have hInt19 : (245294291426197668554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39823777264223982625384622698637400125316247847386147724218078839135961331065374123815879296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9768545225942542506317089050587903501070602468110139508727667447441321504896912203441701710229896557269697214951171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2968492857636742423849 : Int) * (13371821092472119051541872678516751437215062483898032992665182724804329691670439859088231311001 : Int) * (9768545225942542506317089050587903501070602468110139508727667447441321504896912203441701710229896557269697214951171875 : Int) = (39694155406599827649851544134912496966252703216541761683366148372694449099099104341875455881050036435974151678462849 : Int) * 245294291426197668554025 * 39823777264223982625384622698637400125316247847386147724218078839135961331065374123815879296875 := rfl
  have hBridge23 : ((q11EdgeS003G028082P07LogY ^ 2) * q11EdgeS003G028082P07LogH1) = N3.frac (39694155406599827649851544134912496966252703216541761683366148372694449099099104341875455881050036435974151678462849) (9768545225942542506317089050587903501070602468110139508727667447441321504896912203441701710229896557269697214951171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9768545225942542506317089050587903501070602468110139508727667447441321504896912203441701710229896557269697214951171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9768545225942542506317089050587903501070602468110139508727667447441321504896912203441701710229896557269697214951171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9768545225942542506317089050587903501070602468110139508727667447441321504896912203441701710229896557269697214951171875 + (39694155406599827649851544134912496966252703216541761683366148372694449099099104341875455881050036435974151678462849 : Int) * 1) * (9768545225942542506317089050587903501070602468110139508727667447441321504896912203441701710229896557269697214951171875 : Int) = (9808239381349142333966940594722815998036855171326681270411033595814015953996011307783577166110946593705671366629634724 : Int) * 1 * 9768545225942542506317089050587903501070602468110139508727667447441321504896912203441701710229896557269697214951171875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G028082P07LogY ^ 2) * q11EdgeS003G028082P07LogH1)) = N3.frac (9808239381349142333966940594722815998036855171326681270411033595814015953996011307783577166110946593705671366629634724) (9768545225942542506317089050587903501070602468110139508727667447441321504896912203441701710229896557269697214951171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9768545225942542506317089050587903501070602468110139508727667447441321504896912203441701710229896557269697214951171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9768545225942542506317089050587903501070602468110139508727667447441321504896912203441701710229896557269697214951171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9808239381349142333966940594722815998036855171326681270411033595814015953996011307783577166110946593705671366629634724 : Int) * 9768545225942542506317089050587903501070602468110139508727667447441321504896912203441701710229896557269697214951171875 = (9808239381349142333966940594722815998036855171326681270411033595814015953996011307783577166110946593705671366629634724 : Int) * 9768545225942542506317089050587903501070602468110139508727667447441321504896912203441701710229896557269697214951171875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G028082P07LogY ^ 2) * q11EdgeS003G028082P07LogH1)) = q11EdgeS003G028082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082P07LogY ^ 2) 0 5 q11EdgeS003G028082P07LogH1 q11EdgeS003G028082P07LogH0 q11EdgeS003G028082P07LogH1_exact hBridge32
theorem q11EdgeS003G028082P07LogP0_exact : (q11EdgeS003G028082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G028082P07LogP0 := by
  have hBridge1 : q11EdgeS003G028082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G028082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G028082P07LogP1_exact : (q11EdgeS003G028082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G028082P07LogP1 := by
  have hBridge1 : q11EdgeS003G028082P07LogP1 = N3.frac (2968492857636742423849) (245294291426197668554025) := rfl
  have hBridge2 : q11EdgeS003G028082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G028082P07LogY = N3.frac (-54483877043) (495271936845) := rfl
  have hInt4 : (495271936845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (495271936845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (245294291426197668554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54483877043 : Int) * (-54483877043 : Int) * (245294291426197668554025 : Int) = (2968492857636742423849 : Int) * 495271936845 * 495271936845 := rfl
  have hBridge8 : (q11EdgeS003G028082P07LogY * q11EdgeS003G028082P07LogY) = N3.frac (2968492857636742423849) (245294291426197668554025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P07LogY ^ 2) = (q11EdgeS003G028082P07LogY * q11EdgeS003G028082P07LogY) := pow_two q11EdgeS003G028082P07LogY
  have hBridge10 : (q11EdgeS003G028082P07LogY ^ 2) = N3.frac (2968492857636742423849) (245294291426197668554025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (245294291426197668554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (245294291426197668554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2968492857636742423849 : Int) * (245294291426197668554025 : Int) = (2968492857636742423849 : Int) * 1 * 245294291426197668554025 := rfl
  have hBridge15 : (q11EdgeS003G028082P07LogP0 * (q11EdgeS003G028082P07LogY ^ 2)) = N3.frac (2968492857636742423849) (245294291426197668554025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (245294291426197668554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (245294291426197668554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2968492857636742423849 : Int) * 245294291426197668554025 = (2968492857636742423849 : Int) * 245294291426197668554025 := rfl
  have hBridge19 : (q11EdgeS003G028082P07LogP0 * (q11EdgeS003G028082P07LogY ^ 2)) = q11EdgeS003G028082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P07LogY ^ 2) 0 q11EdgeS003G028082P07LogP0 q11EdgeS003G028082P07LogP1 q11EdgeS003G028082P07LogP0_exact hBridge19
theorem q11EdgeS003G028082P07LogP2_exact : (q11EdgeS003G028082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G028082P07LogP2 := by
  have hBridge1 : q11EdgeS003G028082P07LogP2 = N3.frac (8811949845840353123294686807515099563974801) (60169289406280391049269567823436550334343700625) := rfl
  have hBridge2 : q11EdgeS003G028082P07LogP1 = N3.frac (2968492857636742423849) (245294291426197668554025) := rfl
  have hBridge3 : q11EdgeS003G028082P07LogY = N3.frac (-54483877043) (495271936845) := rfl
  have hInt4 : (495271936845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (495271936845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (245294291426197668554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54483877043 : Int) * (-54483877043 : Int) * (245294291426197668554025 : Int) = (2968492857636742423849 : Int) * 495271936845 * 495271936845 := rfl
  have hBridge8 : (q11EdgeS003G028082P07LogY * q11EdgeS003G028082P07LogY) = N3.frac (2968492857636742423849) (245294291426197668554025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P07LogY ^ 2) = (q11EdgeS003G028082P07LogY * q11EdgeS003G028082P07LogY) := pow_two q11EdgeS003G028082P07LogY
  have hBridge10 : (q11EdgeS003G028082P07LogY ^ 2) = N3.frac (2968492857636742423849) (245294291426197668554025) := hBridge9.trans hBridge8
  have hInt11 : (245294291426197668554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (245294291426197668554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (60169289406280391049269567823436550334343700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2968492857636742423849 : Int) * (2968492857636742423849 : Int) * (60169289406280391049269567823436550334343700625 : Int) = (8811949845840353123294686807515099563974801 : Int) * 245294291426197668554025 * 245294291426197668554025 := rfl
  have hBridge15 : (q11EdgeS003G028082P07LogP1 * (q11EdgeS003G028082P07LogY ^ 2)) = N3.frac (8811949845840353123294686807515099563974801) (60169289406280391049269567823436550334343700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (60169289406280391049269567823436550334343700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (60169289406280391049269567823436550334343700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8811949845840353123294686807515099563974801 : Int) * 60169289406280391049269567823436550334343700625 = (8811949845840353123294686807515099563974801 : Int) * 60169289406280391049269567823436550334343700625 := rfl
  have hBridge19 : (q11EdgeS003G028082P07LogP1 * (q11EdgeS003G028082P07LogY ^ 2)) = q11EdgeS003G028082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P07LogY ^ 2) 1 q11EdgeS003G028082P07LogP1 q11EdgeS003G028082P07LogP2 q11EdgeS003G028082P07LogP1_exact hBridge19
theorem q11EdgeS003G028082P07LogP3_exact : (q11EdgeS003G028082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G028082P07LogP3 := by
  have hBridge1 : q11EdgeS003G028082P07LogP3 = N3.frac (26158210179230281712534126432181443397823499501528334829497429049) (14759183210531370333142422489767538358536716806966972190849911238765625) := rfl
  have hBridge2 : q11EdgeS003G028082P07LogP2 = N3.frac (8811949845840353123294686807515099563974801) (60169289406280391049269567823436550334343700625) := rfl
  have hBridge3 : q11EdgeS003G028082P07LogY = N3.frac (-54483877043) (495271936845) := rfl
  have hInt4 : (495271936845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (495271936845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (245294291426197668554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54483877043 : Int) * (-54483877043 : Int) * (245294291426197668554025 : Int) = (2968492857636742423849 : Int) * 495271936845 * 495271936845 := rfl
  have hBridge8 : (q11EdgeS003G028082P07LogY * q11EdgeS003G028082P07LogY) = N3.frac (2968492857636742423849) (245294291426197668554025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P07LogY ^ 2) = (q11EdgeS003G028082P07LogY * q11EdgeS003G028082P07LogY) := pow_two q11EdgeS003G028082P07LogY
  have hBridge10 : (q11EdgeS003G028082P07LogY ^ 2) = N3.frac (2968492857636742423849) (245294291426197668554025) := hBridge9.trans hBridge8
  have hInt11 : (60169289406280391049269567823436550334343700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (245294291426197668554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14759183210531370333142422489767538358536716806966972190849911238765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8811949845840353123294686807515099563974801 : Int) * (2968492857636742423849 : Int) * (14759183210531370333142422489767538358536716806966972190849911238765625 : Int) = (26158210179230281712534126432181443397823499501528334829497429049 : Int) * 60169289406280391049269567823436550334343700625 * 245294291426197668554025 := rfl
  have hBridge15 : (q11EdgeS003G028082P07LogP2 * (q11EdgeS003G028082P07LogY ^ 2)) = N3.frac (26158210179230281712534126432181443397823499501528334829497429049) (14759183210531370333142422489767538358536716806966972190849911238765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14759183210531370333142422489767538358536716806966972190849911238765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14759183210531370333142422489767538358536716806966972190849911238765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26158210179230281712534126432181443397823499501528334829497429049 : Int) * 14759183210531370333142422489767538358536716806966972190849911238765625 = (26158210179230281712534126432181443397823499501528334829497429049 : Int) * 14759183210531370333142422489767538358536716806966972190849911238765625 := rfl
  have hBridge19 : (q11EdgeS003G028082P07LogP2 * (q11EdgeS003G028082P07LogY ^ 2)) = q11EdgeS003G028082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P07LogY ^ 2) 2 q11EdgeS003G028082P07LogP2 q11EdgeS003G028082P07LogP3 q11EdgeS003G028082P07LogP2_exact hBridge19
theorem q11EdgeS003G028082P07LogP4_exact : (q11EdgeS003G028082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G028082P07LogP4 := by
  have hBridge1 : q11EdgeS003G028082P07LogP4 = N3.frac (77650460085605823174829955977443587962945898402719455968162026231107844108174162989601) (3620343387656725693216783881694309102301477077035104338565279894466905575551397647619625390625) := rfl
  have hBridge2 : q11EdgeS003G028082P07LogP3 = N3.frac (26158210179230281712534126432181443397823499501528334829497429049) (14759183210531370333142422489767538358536716806966972190849911238765625) := rfl
  have hBridge3 : q11EdgeS003G028082P07LogY = N3.frac (-54483877043) (495271936845) := rfl
  have hInt4 : (495271936845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (495271936845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (245294291426197668554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54483877043 : Int) * (-54483877043 : Int) * (245294291426197668554025 : Int) = (2968492857636742423849 : Int) * 495271936845 * 495271936845 := rfl
  have hBridge8 : (q11EdgeS003G028082P07LogY * q11EdgeS003G028082P07LogY) = N3.frac (2968492857636742423849) (245294291426197668554025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P07LogY ^ 2) = (q11EdgeS003G028082P07LogY * q11EdgeS003G028082P07LogY) := pow_two q11EdgeS003G028082P07LogY
  have hBridge10 : (q11EdgeS003G028082P07LogY ^ 2) = N3.frac (2968492857636742423849) (245294291426197668554025) := hBridge9.trans hBridge8
  have hInt11 : (14759183210531370333142422489767538358536716806966972190849911238765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (245294291426197668554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3620343387656725693216783881694309102301477077035104338565279894466905575551397647619625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26158210179230281712534126432181443397823499501528334829497429049 : Int) * (2968492857636742423849 : Int) * (3620343387656725693216783881694309102301477077035104338565279894466905575551397647619625390625 : Int) = (77650460085605823174829955977443587962945898402719455968162026231107844108174162989601 : Int) * 14759183210531370333142422489767538358536716806966972190849911238765625 * 245294291426197668554025 := rfl
  have hBridge15 : (q11EdgeS003G028082P07LogP3 * (q11EdgeS003G028082P07LogY ^ 2)) = N3.frac (77650460085605823174829955977443587962945898402719455968162026231107844108174162989601) (3620343387656725693216783881694309102301477077035104338565279894466905575551397647619625390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3620343387656725693216783881694309102301477077035104338565279894466905575551397647619625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3620343387656725693216783881694309102301477077035104338565279894466905575551397647619625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (77650460085605823174829955977443587962945898402719455968162026231107844108174162989601 : Int) * 3620343387656725693216783881694309102301477077035104338565279894466905575551397647619625390625 = (77650460085605823174829955977443587962945898402719455968162026231107844108174162989601 : Int) * 3620343387656725693216783881694309102301477077035104338565279894466905575551397647619625390625 := rfl
  have hBridge19 : (q11EdgeS003G028082P07LogP3 * (q11EdgeS003G028082P07LogY ^ 2)) = q11EdgeS003G028082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P07LogY ^ 2) 3 q11EdgeS003G028082P07LogP3 q11EdgeS003G028082P07LogP4 q11EdgeS003G028082P07LogP3_exact hBridge19
theorem q11EdgeS003G028082P07LogP5_exact : (q11EdgeS003G028082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G028082P07LogP5 := by
  have hBridge1 : q11EdgeS003G028082P07LogP5 = N3.frac (230504836156327836779986466392595866645947476256109826163815478212008383987739265048539984075892328921394249) (888049565994776591483371731871627591006418406191830864429787949767392864081537473040154700929990596115427019541015625) := rfl
  have hBridge2 : q11EdgeS003G028082P07LogP4 = N3.frac (77650460085605823174829955977443587962945898402719455968162026231107844108174162989601) (3620343387656725693216783881694309102301477077035104338565279894466905575551397647619625390625) := rfl
  have hBridge3 : q11EdgeS003G028082P07LogY = N3.frac (-54483877043) (495271936845) := rfl
  have hInt4 : (495271936845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (495271936845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (245294291426197668554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54483877043 : Int) * (-54483877043 : Int) * (245294291426197668554025 : Int) = (2968492857636742423849 : Int) * 495271936845 * 495271936845 := rfl
  have hBridge8 : (q11EdgeS003G028082P07LogY * q11EdgeS003G028082P07LogY) = N3.frac (2968492857636742423849) (245294291426197668554025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P07LogY ^ 2) = (q11EdgeS003G028082P07LogY * q11EdgeS003G028082P07LogY) := pow_two q11EdgeS003G028082P07LogY
  have hBridge10 : (q11EdgeS003G028082P07LogY ^ 2) = N3.frac (2968492857636742423849) (245294291426197668554025) := hBridge9.trans hBridge8
  have hInt11 : (3620343387656725693216783881694309102301477077035104338565279894466905575551397647619625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (245294291426197668554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (888049565994776591483371731871627591006418406191830864429787949767392864081537473040154700929990596115427019541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (77650460085605823174829955977443587962945898402719455968162026231107844108174162989601 : Int) * (2968492857636742423849 : Int) * (888049565994776591483371731871627591006418406191830864429787949767392864081537473040154700929990596115427019541015625 : Int) = (230504836156327836779986466392595866645947476256109826163815478212008383987739265048539984075892328921394249 : Int) * 3620343387656725693216783881694309102301477077035104338565279894466905575551397647619625390625 * 245294291426197668554025 := rfl
  have hBridge15 : (q11EdgeS003G028082P07LogP4 * (q11EdgeS003G028082P07LogY ^ 2)) = N3.frac (230504836156327836779986466392595866645947476256109826163815478212008383987739265048539984075892328921394249) (888049565994776591483371731871627591006418406191830864429787949767392864081537473040154700929990596115427019541015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (888049565994776591483371731871627591006418406191830864429787949767392864081537473040154700929990596115427019541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (888049565994776591483371731871627591006418406191830864429787949767392864081537473040154700929990596115427019541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (230504836156327836779986466392595866645947476256109826163815478212008383987739265048539984075892328921394249 : Int) * 888049565994776591483371731871627591006418406191830864429787949767392864081537473040154700929990596115427019541015625 = (230504836156327836779986466392595866645947476256109826163815478212008383987739265048539984075892328921394249 : Int) * 888049565994776591483371731871627591006418406191830864429787949767392864081537473040154700929990596115427019541015625 := rfl
  have hBridge19 : (q11EdgeS003G028082P07LogP4 * (q11EdgeS003G028082P07LogY ^ 2)) = q11EdgeS003G028082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P07LogY ^ 2) 4 q11EdgeS003G028082P07LogP4 q11EdgeS003G028082P07LogP5 q11EdgeS003G028082P07LogP4_exact hBridge19
theorem q11EdgeS003G028082P07LogP6_exact : (q11EdgeS003G028082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G028082P07LogP6 := by
  have hBridge1 : q11EdgeS003G028082P07LogP6 = N3.frac (684251959780786726914748505513450821770457702618678491519257705545479924426414450993683320933017322403328886522333530900789044401) (217833489042031088298697851530350786949341357797746935740787986979365116104417350620588426282039686307472156429619467719717619227773681640625) := rfl
  have hBridge2 : q11EdgeS003G028082P07LogP5 = N3.frac (230504836156327836779986466392595866645947476256109826163815478212008383987739265048539984075892328921394249) (888049565994776591483371731871627591006418406191830864429787949767392864081537473040154700929990596115427019541015625) := rfl
  have hBridge3 : q11EdgeS003G028082P07LogY = N3.frac (-54483877043) (495271936845) := rfl
  have hInt4 : (495271936845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (495271936845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (245294291426197668554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54483877043 : Int) * (-54483877043 : Int) * (245294291426197668554025 : Int) = (2968492857636742423849 : Int) * 495271936845 * 495271936845 := rfl
  have hBridge8 : (q11EdgeS003G028082P07LogY * q11EdgeS003G028082P07LogY) = N3.frac (2968492857636742423849) (245294291426197668554025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P07LogY ^ 2) = (q11EdgeS003G028082P07LogY * q11EdgeS003G028082P07LogY) := pow_two q11EdgeS003G028082P07LogY
  have hBridge10 : (q11EdgeS003G028082P07LogY ^ 2) = N3.frac (2968492857636742423849) (245294291426197668554025) := hBridge9.trans hBridge8
  have hInt11 : (888049565994776591483371731871627591006418406191830864429787949767392864081537473040154700929990596115427019541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (245294291426197668554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (217833489042031088298697851530350786949341357797746935740787986979365116104417350620588426282039686307472156429619467719717619227773681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (230504836156327836779986466392595866645947476256109826163815478212008383987739265048539984075892328921394249 : Int) * (2968492857636742423849 : Int) * (217833489042031088298697851530350786949341357797746935740787986979365116104417350620588426282039686307472156429619467719717619227773681640625 : Int) = (684251959780786726914748505513450821770457702618678491519257705545479924426414450993683320933017322403328886522333530900789044401 : Int) * 888049565994776591483371731871627591006418406191830864429787949767392864081537473040154700929990596115427019541015625 * 245294291426197668554025 := rfl
  have hBridge15 : (q11EdgeS003G028082P07LogP5 * (q11EdgeS003G028082P07LogY ^ 2)) = N3.frac (684251959780786726914748505513450821770457702618678491519257705545479924426414450993683320933017322403328886522333530900789044401) (217833489042031088298697851530350786949341357797746935740787986979365116104417350620588426282039686307472156429619467719717619227773681640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (217833489042031088298697851530350786949341357797746935740787986979365116104417350620588426282039686307472156429619467719717619227773681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (217833489042031088298697851530350786949341357797746935740787986979365116104417350620588426282039686307472156429619467719717619227773681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (684251959780786726914748505513450821770457702618678491519257705545479924426414450993683320933017322403328886522333530900789044401 : Int) * 217833489042031088298697851530350786949341357797746935740787986979365116104417350620588426282039686307472156429619467719717619227773681640625 = (684251959780786726914748505513450821770457702618678491519257705545479924426414450993683320933017322403328886522333530900789044401 : Int) * 217833489042031088298697851530350786949341357797746935740787986979365116104417350620588426282039686307472156429619467719717619227773681640625 := rfl
  have hBridge19 : (q11EdgeS003G028082P07LogP5 * (q11EdgeS003G028082P07LogY ^ 2)) = q11EdgeS003G028082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P07LogY ^ 2) 5 q11EdgeS003G028082P07LogP5 q11EdgeS003G028082P07LogP6 q11EdgeS003G028082P07LogP5_exact hBridge19
def q11EdgeS003G028082P07LogPositive : QI := ⟨((129807558157 : Rat) / 274877906944), ((64903779079 : Rat) / 137438953472)⟩
theorem q11EdgeS003G028082P07LogPositive_exact : logPos q11EdgeS003G028082P07LogArgument q11EdgeS003G028082P07LogK = q11EdgeS003G028082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G028082P07LogArgument q11EdgeS003G028082P07LogK q11EdgeS003G028082P07LogDown q11EdgeS003G028082P07LogUp q11EdgeS003G028082P07LogY q11EdgeS003G028082P07LogH0 q11EdgeS003G028082P07LogP6 q11EdgeS003G028082P07LogPositive
    q11EdgeS003G028082P07LogDown_exact q11EdgeS003G028082P07LogUp_exact q11EdgeS003G028082P07LogY_exact q11EdgeS003G028082P07LogH0_exact q11EdgeS003G028082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082P07LogDown = N3.frac (220394029901) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G028082P07LogUp = N3.frac (881576119605) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G028082P07LogY = N3.frac (-54483877043) (495271936845) := rfl
  have hBridge7 : q11EdgeS003G028082P07LogH0 = N3.frac (9808239381349142333966940594722815998036855171326681270411033595814015953996011307783577166110946593705671366629634724) (9768545225942542506317089050587903501070602468110139508727667447441321504896912203441701710229896557269697214951171875) := rfl
  have hBridge8 : q11EdgeS003G028082P07LogP6 = N3.frac (684251959780786726914748505513450821770457702618678491519257705545479924426414450993683320933017322403328886522333530900789044401) (217833489042031088298697851530350786949341357797746935740787986979365116104417350620588426282039686307472156429619467719717619227773681640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (220394029901 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 220394029900 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G028082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (495271936845 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 495271936844 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-54483877043 : Int) * 1 < (0 : Int) * 495271936845 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54483877042 rfl
  have hBridge16 : q11EdgeS003G028082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G028082P07LogY) = N3.frac (54483877043) (495271936845) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-54483877043) (495271936845))
  have hInt18 : (495271936845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9768545225942542506317089050587903501070602468110139508727667447441321504896912203441701710229896557269697214951171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4838086314210541167787405341807013152903193815471946141270708638333320541216643859058488281068309818142960404675569186633740234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-54483877043 : Int) * (9808239381349142333966940594722815998036855171326681270411033595814015953996011307783577166110946593705671366629634724 : Int) * (4838086314210541167787405341807013152903193815471946141270708638333320541216643859058488281068309818142960404675569186633740234375 : Int) = (-534390908461737058377360833789763201503753346536961601522325788504873004733559024605718047173091200707799476471214791622419241132 : Int) * 495271936845 * 9768545225942542506317089050587903501070602468110139508727667447441321504896912203441701710229896557269697214951171875 := rfl
  have hBridge22 : (q11EdgeS003G028082P07LogY * q11EdgeS003G028082P07LogH0) = N3.frac (-534390908461737058377360833789763201503753346536961601522325788504873004733559024605718047173091200707799476471214791622419241132) (4838086314210541167787405341807013152903193815471946141270708638333320541216643859058488281068309818142960404675569186633740234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4838086314210541167787405341807013152903193815471946141270708638333320541216643859058488281068309818142960404675569186633740234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4838086314210541167787405341807013152903193815471946141270708638333320541216643859058488281068309818142960404675569186633740234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-534390908461737058377360833789763201503753346536961601522325788504873004733559024605718047173091200707799476471214791622419241132 : Int) * (4838086314210541167787405341807013152903193815471946141270708638333320541216643859058488281068309818142960404675569186633740234375 : Int) = (-1068781816923474116754721667579526403007506693073923203044651577009746009467118049211436094346182401415598952942429583244838482264 : Int) * 1 * 4838086314210541167787405341807013152903193815471946141270708638333320541216643859058488281068309818142960404675569186633740234375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G028082P07LogY * q11EdgeS003G028082P07LogH0)) = N3.frac (-1068781816923474116754721667579526403007506693073923203044651577009746009467118049211436094346182401415598952942429583244838482264) (4838086314210541167787405341807013152903193815471946141270708638333320541216643859058488281068309818142960404675569186633740234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (495271936845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (217833489042031088298697851530350786949341357797746935740787986979365116104417350620588426282039686307472156429619467719717619227773681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (107886814027550820714399300818877081554670243173552268641503821177778802101463082502082292618296297674657961110806453703862500871411684523468760986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54483877043 : Int) * (684251959780786726914748505513450821770457702618678491519257705545479924426414450993683320933017322403328886522333530900789044401 : Int) * (107886814027550820714399300818877081554670243173552268641503821177778802101463082502082292618296297674657961110806453703862500871411684523468760986328125 : Int) = (37280699643128165263029576317662862155968925039308338047083955095570227446873697249298191227394423832812060307172919971034631326825551586243 : Int) * 495271936845 * 217833489042031088298697851530350786949341357797746935740787986979365116104417350620588426282039686307472156429619467719717619227773681640625 := rfl
  have hBridge32 : ((-q11EdgeS003G028082P07LogY) * q11EdgeS003G028082P07LogP6) = N3.frac (37280699643128165263029576317662862155968925039308338047083955095570227446873697249298191227394423832812060307172919971034631326825551586243) (107886814027550820714399300818877081554670243173552268641503821177778802101463082502082292618296297674657961110806453703862500871411684523468760986328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (495271936845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (495271936845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (245294291426197668554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-54483877043 : Int) * (-54483877043 : Int) * (245294291426197668554025 : Int) = (2968492857636742423849 : Int) * 495271936845 * 495271936845 := rfl
  have hBridge37 : (q11EdgeS003G028082P07LogY * q11EdgeS003G028082P07LogY) = N3.frac (2968492857636742423849) (245294291426197668554025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G028082P07LogY ^ 2) = (q11EdgeS003G028082P07LogY * q11EdgeS003G028082P07LogY) := pow_two q11EdgeS003G028082P07LogY
  have hBridge39 : (q11EdgeS003G028082P07LogY ^ 2) = N3.frac (2968492857636742423849) (245294291426197668554025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (245294291426197668554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (245294291426197668554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 245294291426197668554025 - (2968492857636742423849 : Int) * 1) * (245294291426197668554025 : Int) = (242325798568560926130176 : Int) * 1 * 245294291426197668554025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G028082P07LogY ^ 2)) = N3.frac (242325798568560926130176) (245294291426197668554025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (107886814027550820714399300818877081554670243173552268641503821177778802101463082502082292618296297674657961110806453703862500871411684523468760986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (245294291426197668554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (106581193603154087636473623923622471236981604306072118506452198912317479192105700481889294115950171403079275280001063745953308726201997380812800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (242325798568560926130176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (37280699643128165263029576317662862155968925039308338047083955095570227446873697249298191227394423832812060307172919971034631326825551586243 : Int) * 245294291426197668554025 * (106581193603154087636473623923622471236981604306072118506452198912317479192105700481889294115950171403079275280001063745953308726201997380812800000000000 : Int) = (37280699643128165263029576317662862155968925039308338047083955095570227446873697249298191227394423832812060307172919971034631326825551586243 : Int) * 107886814027550820714399300818877081554670243173552268641503821177778802101463082502082292618296297674657961110806453703862500871411684523468760986328125 * (242325798568560926130176 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G028082P07LogY) * q11EdgeS003G028082P07LogP6) / ((1 : Rat) - (q11EdgeS003G028082P07LogY ^ 2))) = N3.frac (37280699643128165263029576317662862155968925039308338047083955095570227446873697249298191227394423832812060307172919971034631326825551586243) (106581193603154087636473623923622471236981604306072118506452198912317479192105700481889294115950171403079275280001063745953308726201997380812800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (106581193603154087636473623923622471236981604306072118506452198912317479192105700481889294115950171403079275280001063745953308726201997380812800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (53290596801577043818236811961811235618490802153036059253226099456158739596052850240944647057975085701539637640000531872976654363100998690406400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (37280699643128165263029576317662862155968925039308338047083955095570227446873697249298191227394423832812060307172919971034631326825551586243 : Int) * (53290596801577043818236811961811235618490802153036059253226099456158739596052850240944647057975085701539637640000531872976654363100998690406400000000000 : Int) = (37280699643128165263029576317662862155968925039308338047083955095570227446873697249298191227394423832812060307172919971034631326825551586243 : Int) * 1 * 106581193603154087636473623923622471236981604306072118506452198912317479192105700481889294115950171403079275280001063745953308726201997380812800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G028082P07LogY) * q11EdgeS003G028082P07LogP6) / ((1 : Rat) - (q11EdgeS003G028082P07LogY ^ 2)))) = N3.frac (37280699643128165263029576317662862155968925039308338047083955095570227446873697249298191227394423832812060307172919971034631326825551586243) (53290596801577043818236811961811235618490802153036059253226099456158739596052850240944647057975085701539637640000531872976654363100998690406400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G028082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G028082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G028082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G028082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((881576119605 : Int) * 274877906944 - (220394029901 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS003G028082P07LogUp - q11EdgeS003G028082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (881576119604 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (220394029901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (881576119604 : Int) = (1 : Int) * 1099511627776 * (220394029901 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G028082P07LogUp - q11EdgeS003G028082P07LogDown) / q11EdgeS003G028082P07LogDown) = N3.frac (1) (881576119604) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (4838086314210541167787405341807013152903193815471946141270708638333320541216643859058488281068309818142960404675569186633740234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (53290596801577043818236811961811235618490802153036059253226099456158739596052850240944647057975085701539637640000531872976654363100998690406400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (117239312963469496400120986315984718360679764736679330357097418803549227111316270530078223527545188543387202808001170120548639598822197118894080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1068781816923474116754721667579526403007506693073923203044651577009746009467118049211436094346182401415598952942429583244838482264 : Int) * 53290596801577043818236811961811235618490802153036059253226099456158739596052850240944647057975085701539637640000531872976654363100998690406400000000000 - (37280699643128165263029576317662862155968925039308338047083955095570227446873697249298191227394423832812060307172919971034631326825551586243 : Int) * 4838086314210541167787405341807013152903193815471946141270708638333320541216643859058488281068309818142960404675569186633740234375) * (117239312963469496400120986315984718360679764736679330357097418803549227111316270530078223527545188543387202808001170120548639598822197118894080000000000 : Int) = (-25899340728235852532818457475881294756379460049114044892258876052142514938509954689544584476728573364903075897542585396162591667280857418612467286609581 : Int) * 4838086314210541167787405341807013152903193815471946141270708638333320541216643859058488281068309818142960404675569186633740234375 * 53290596801577043818236811961811235618490802153036059253226099456158739596052850240944647057975085701539637640000531872976654363100998690406400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G028082P07LogY * q11EdgeS003G028082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G028082P07LogY) * q11EdgeS003G028082P07LogP6) / ((1 : Rat) - (q11EdgeS003G028082P07LogY ^ 2))))) = N3.frac (-25899340728235852532818457475881294756379460049114044892258876052142514938509954689544584476728573364903075897542585396162591667280857418612467286609581) (117239312963469496400120986315984718360679764736679330357097418803549227111316270530078223527545188543387202808001170120548639598822197118894080000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G028082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (117239312963469496400120986315984718360679764736679330357097418803549227111316270530078223527545188543387202808001170120548639598822197118894080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (5724575828294409003912157534960191326205066637533170427592647402517052105044739771976475758180917409345078262109432134792414042911240093696000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-25899340728235852532818457475881294756379460049114044892258876052142514938509954689544584476728573364903075897542585396162591667280857418612467286609581 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 117239312963469496400120986315984718360679764736679330357097418803549227111316270530078223527545188543387202808001170120548639598822197118894080000000000) * (5724575828294409003912157534960191326205066637533170427592647402517052105044739771976475758180917409345078262109432134792414042911240093696000000000000000000000 : Int) = (2703357348787991957329686632200635498894493545736968133837024704234857475529485851031906032466316204827102109291409077888686736812878077427441547782799343869607 : Int) * 117239312963469496400120986315984718360679764736679330357097418803549227111316270530078223527545188543387202808001170120548639598822197118894080000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G028082P07LogY * q11EdgeS003G028082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G028082P07LogY) * q11EdgeS003G028082P07LogP6) / ((1 : Rat) - (q11EdgeS003G028082P07LogY ^ 2))))) + ((q11EdgeS003G028082P07LogK : Rat) * L2.lo)) = N3.frac (2703357348787991957329686632200635498894493545736968133837024704234857475529485851031906032466316204827102109291409077888686736812878077427441547782799343869607) (5724575828294409003912157534960191326205066637533170427592647402517052105044739771976475758180917409345078262109432134792414042911240093696000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (4838086314210541167787405341807013152903193815471946141270708638333320541216643859058488281068309818142960404675569186633740234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (53290596801577043818236811961811235618490802153036059253226099456158739596052850240944647057975085701539637640000531872976654363100998690406400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (195398854939115827333534977193307863934466274561132217261829031339248711852193784216797039212575314238978671346668616867581065998036995198156800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1068781816923474116754721667579526403007506693073923203044651577009746009467118049211436094346182401415598952942429583244838482264 : Int) * 53290596801577043818236811961811235618490802153036059253226099456158739596052850240944647057975085701539637640000531872976654363100998690406400000000000 + (37280699643128165263029576317662862155968925039308338047083955095570227446873697249298191227394423832812060307172919971034631326825551586243 : Int) * 4838086314210541167787405341807013152903193815471946141270708638333320541216643859058488281068309818142960404675569186633740234375) * (195398854939115827333534977193307863934466274561132217261829031339248711852193784216797039212575314238978671346668616867581065998036995198156800000000000 : Int) = (-43165567880119695757314489247873274367636239092712969370143198941225575893482409481297233681386102205837567387797020551351718032347175067957391432716853 : Int) * 4838086314210541167787405341807013152903193815471946141270708638333320541216643859058488281068309818142960404675569186633740234375 * 53290596801577043818236811961811235618490802153036059253226099456158739596052850240944647057975085701539637640000531872976654363100998690406400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G028082P07LogY * q11EdgeS003G028082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G028082P07LogY) * q11EdgeS003G028082P07LogP6) / ((1 : Rat) - (q11EdgeS003G028082P07LogY ^ 2))))) = N3.frac (-43165567880119695757314489247873274367636239092712969370143198941225575893482409481297233681386102205837567387797020551351718032347175067957391432716853) (195398854939115827333534977193307863934466274561132217261829031339248711852193784216797039212575314238978671346668616867581065998036995198156800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (195398854939115827333534977193307863934466274561132217261829031339248711852193784216797039212575314238978671346668616867581065998036995198156800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (881576119604 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (195398854939115827333534977193307863934466274561132217261829031339248711852193784216797039212575314238978671346668616867581065998036995198156800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-43165567880119695757314489247873274367636239092712969370143198941225575893482409481297233681386102205837567387797020551351718032347175067957391432716853 : Int) * 881576119604 + (1 : Int) * 195398854939115827333534977193307863934466274561132217261829031339248711852193784216797039212575314238978671346668616867581065998036995198156800000000000) * (195398854939115827333534977193307863934466274561132217261829031339248711852193784216797039212575314238978671346668616867581065998036995198156800000000000 : Int) = (-43165567879898048584037055067882783118316166313671251344634916621415110938982288908800054956847057506974765823947210179184203417448217898498191432716853 : Int) * 195398854939115827333534977193307863934466274561132217261829031339248711852193784216797039212575314238978671346668616867581065998036995198156800000000000 * 881576119604 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G028082P07LogY * q11EdgeS003G028082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G028082P07LogY) * q11EdgeS003G028082P07LogP6) / ((1 : Rat) - (q11EdgeS003G028082P07LogY ^ 2))))) + ((q11EdgeS003G028082P07LogUp - q11EdgeS003G028082P07LogDown) / q11EdgeS003G028082P07LogDown)) = N3.frac (-43165567879898048584037055067882783118316166313671251344634916621415110938982288908800054956847057506974765823947210179184203417448217898498191432716853) (195398854939115827333534977193307863934466274561132217261829031339248711852193784216797039212575314238978671346668616867581065998036995198156800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G028082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (195398854939115827333534977193307863934466274561132217261829031339248711852193784216797039212575314238978671346668616867581065998036995198156800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1908191942764803001304052511653397108735022212511056809197549134172350701681579923992158586060305803115026087369810711597471347637080031232000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-43165567879898048584037055067882783118316166313671251344634916621415110938982288908800054956847057506974765823947210179184203417448217898498191432716853 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 195398854939115827333534977193307863934466274561132217261829031339248711852193784216797039212575314238978671346668616867581065998036995198156800000000000) * (1908191942764803001304052511653397108735022212511056809197549134172350701681579923992158586060305803115026087369810711597471347637080031232000000000000000000000 : Int) = (901119116267498350726325618092189280585109197003912535560235543404297018299504378128280212803414892677528415120277708208915383944460788986785546308105826164851 : Int) * 195398854939115827333534977193307863934466274561132217261829031339248711852193784216797039212575314238978671346668616867581065998036995198156800000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G028082P07LogY * q11EdgeS003G028082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G028082P07LogY) * q11EdgeS003G028082P07LogP6) / ((1 : Rat) - (q11EdgeS003G028082P07LogY ^ 2))))) + ((q11EdgeS003G028082P07LogUp - q11EdgeS003G028082P07LogDown) / q11EdgeS003G028082P07LogDown)) + ((q11EdgeS003G028082P07LogK : Rat) * L2.hi)) = N3.frac (901119116267498350726325618092189280585109197003912535560235543404297018299504378128280212803414892677528415120277708208915383944460788986785546308105826164851) (1908191942764803001304052511653397108735022212511056809197549134172350701681579923992158586060305803115026087369810711597471347637080031232000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (5724575828294409003912157534960191326205066637533170427592647402517052105044739771976475758180917409345078262109432134792414042911240093696000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (519230232628 : Int) * 5724575828294409003912157534960191326205066637533170427592647402517052105044739771976475758180917409345078262109432134792414042911240093696000000000000000000000 ≤ (2703357348787991957329686632200635498894493545736968133837024704234857475529485851031906032466316204827102109291409077888686736812878077427441547782799343869607 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4165046152872764304144969386289864317789901188887516418684186279609751401382467805032813695073581666013843820849327337572109025937022420670590272056359263404032 rfl
  have hInt115 : (2703357348787991957329686632200635498894493545736968133837024704234857475529485851031906032466316204827102109291409077888686736812878077427441547782799343869607 : Int) * 1099511627776 < ((519230232628 : Int)+1) * 5724575828294409003912157534960191326205066637533170427592647402517052105044739771976475758180917409345078262109432134792414042911240093696000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1559529675421644699767188148670327008415165448645654008908461122907300703662271966943662063107335743331234441260104797220305016974217673025409727943640736595967 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G028082P07LogY * q11EdgeS003G028082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G028082P07LogY) * q11EdgeS003G028082P07LogP6) / ((1 : Rat) - (q11EdgeS003G028082P07LogY ^ 2))))) + ((q11EdgeS003G028082P07LogK : Rat) * L2.lo))) = N3.frac (519230232628) 1099511627776 := root129_rdn_cert (519230232628 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1908191942764803001304052511653397108735022212511056809197549134172350701681579923992158586060305803115026087369810711597471347637080031232000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((519230232632 : Int)-1) * 1908191942764803001304052511653397108735022212511056809197549134172350701681579923992158586060305803115026087369810711597471347637080031232000000000000000000000 < (901119116267498350726325618092189280585109197003912535560235543404297018299504378128280212803414892677528415120277708208915383944460788986785546308105826164851 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 979213364507450255119132317723421365411788515266049055068228581228491467796188058997768992935330968729447068760613811263960899309724243662864149784614326501375 rfl
  have hInt119 : (901119116267498350726325618092189280585109197003912535560235543404297018299504378128280212803414892677528415120277708208915383944460788986785546308105826164851 : Int) * 1099511627776 ≤ (519230232632 : Int) * 1908191942764803001304052511653397108735022212511056809197549134172350701681579923992158586060305803115026087369810711597471347637080031232000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 928978578257352746184920193929975743323233697245007754129320552943859233885391864994389593124974834385579018609196900333510448327355787569135850215385673498624 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G028082P07LogY * q11EdgeS003G028082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G028082P07LogY) * q11EdgeS003G028082P07LogP6) / ((1 : Rat) - (q11EdgeS003G028082P07LogY ^ 2))))) + ((q11EdgeS003G028082P07LogUp - q11EdgeS003G028082P07LogDown) / q11EdgeS003G028082P07LogDown)) + ((q11EdgeS003G028082P07LogK : Rat) * L2.hi))) = N3.frac (519230232632) 1099511627776 := root129_rup_cert (519230232632 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G028082P07LogPositive.lo = N3.frac (129807558157) (274877906944) := rfl
  have hBridge122 : q11EdgeS003G028082P07LogPositive.hi = N3.frac (64903779079) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (519230232628 : Int) * 274877906944 = (129807558157 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G028082P07LogY * q11EdgeS003G028082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G028082P07LogY) * q11EdgeS003G028082P07LogP6) / ((1 : Rat) - (q11EdgeS003G028082P07LogY ^ 2))))) + ((q11EdgeS003G028082P07LogK : Rat) * L2.lo))) = q11EdgeS003G028082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (519230232632 : Int) * 137438953472 = (64903779079 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G028082P07LogY * q11EdgeS003G028082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G028082P07LogY) * q11EdgeS003G028082P07LogP6) / ((1 : Rat) - (q11EdgeS003G028082P07LogY ^ 2))))) + ((q11EdgeS003G028082P07LogUp - q11EdgeS003G028082P07LogDown) / q11EdgeS003G028082P07LogDown)) + ((q11EdgeS003G028082P07LogK : Rat) * L2.hi))) = q11EdgeS003G028082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G028082P07LogValue : QI := ⟨((129807558157 : Rat) / 274877906944), ((64903779079 : Rat) / 137438953472)⟩
theorem q11EdgeS003G028082P07LogValue_exact : logI q11EdgeS003G028082P07LogArgument = q11EdgeS003G028082P07LogValue := by
  refine q11LogI082_exact q11EdgeS003G028082P07LogArgument q11EdgeS003G028082P07LogK q11EdgeS003G028082P07LogPositive q11EdgeS003G028082P07LogValue q11EdgeS003G028082P07LogK_exact q11EdgeS003G028082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082P07LogArgument = N3.frac (1065782755058170346957682181972318171529) (664628105168841858392775105548625390625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (664628105168841858392775105548625390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 664628105168841858392775105548625390624 rfl
  have hInt7 : (0 : Int) * 664628105168841858392775105548625390625 < (1065782755058170346957682181972318171529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1065782755058170346957682181972318171528 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G028082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G028082P07LogPositive.lo = N3.frac (129807558157) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G028082P07LogPositive.hi = N3.frac (64903779079) (137438953472) := rfl
  have hBridge11 : q11EdgeS003G028082P07LogValue.lo = N3.frac (129807558157) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G028082P07LogValue.hi = N3.frac (64903779079) (137438953472) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (129807558157 : Int) * 274877906944 = (129807558157 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G028082P07LogPositive.lo = q11EdgeS003G028082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (64903779079 : Int) * 137438953472 = (64903779079 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS003G028082P07LogPositive.hi = q11EdgeS003G028082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G028082P07AtanMagnitude : Rat := ((31039856648466780227 : Rat) / 10114843266250000000)
def q11EdgeS003G028082P07AtanReduced : Rat := ((10114843266250000000 : Rat) / 31039856648466780227)
def q11EdgeS003G028082P07AtanRatio : Rat := ((9419516416533219773 : Rat) / 134274269860117120908)
def q11EdgeS003G028082P07AtanDown : Rat := ((9641523129 : Rat) / 137438953472)
def q11EdgeS003G028082P07AtanUp : Rat := ((77132185033 : Rat) / 1099511627776)
def q11EdgeS003G028082P07AtanIndex : Nat := 1
theorem q11EdgeS003G028082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G028082P07AtanArgument = q11EdgeS003G028082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS003G028082P07AtanArgument = N3.frac (31039856648466780227) (10114843266250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10114843266250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10114843266249999999 rfl
  have hInt5 : (0 : Int) * 10114843266250000000 ≤ (31039856648466780227 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31039856648466780227 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G028082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G028082P07AtanMagnitude = N3.frac (31039856648466780227) (10114843266250000000) := rfl
  have hInt8 : (10114843266250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10114843266250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (31039856648466780227 : Int) * 10114843266250000000 = (31039856648466780227 : Int) * 10114843266250000000 := rfl
  have hBridge11 : q11EdgeS003G028082P07AtanArgument = q11EdgeS003G028082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G028082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS003G028082P07AtanMagnitude = q11EdgeS003G028082P07AtanReduced := by
  have hBridge1 : q11EdgeS003G028082P07AtanMagnitude = N3.frac (31039856648466780227) (10114843266250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10114843266250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10114843266249999999 rfl
  have hInt5 : (1 : Int) * 10114843266250000000 < (31039856648466780227 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20925013382216780226 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G028082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (10114843266250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (31039856648466780227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (31039856648466780227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 10114843266250000000 * (31039856648466780227 : Int) = (10114843266250000000 : Int) * 1 * (31039856648466780227 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G028082P07AtanMagnitude) = N3.frac (10114843266250000000) (31039856648466780227) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G028082P07AtanReduced = N3.frac (10114843266250000000) (31039856648466780227) := rfl
  have hInt14 : (31039856648466780227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (31039856648466780227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (10114843266250000000 : Int) * 31039856648466780227 = (10114843266250000000 : Int) * 31039856648466780227 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G028082P07AtanMagnitude) = q11EdgeS003G028082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G028082P07AtanIndex_exact : atIdx q11EdgeS003G028082P07AtanReduced = q11EdgeS003G028082P07AtanIndex := by
  have hBridge1 : q11EdgeS003G028082P07AtanReduced = N3.frac (10114843266250000000) (31039856648466780227) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (31039856648466780227 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31039856648466780226 rfl
  have hInt12 : (1 : Int) * 31039856648466780227 ≤ (10114843266250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49878889481533219773 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G028082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (31039856648466780227 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31039856648466780226 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (10114843266250000000 : Int) * 8 < (3 : Int) * 31039856648466780227 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12200823815400340680 rfl
  have hBridge25 : q11EdgeS003G028082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G028082P07AtanIndex]
theorem q11EdgeS003G028082P07AtanRatio_exact : (q11EdgeS003G028082P07AtanReduced - (q11EdgeS003G028082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS003G028082P07AtanReduced * ((q11EdgeS003G028082P07AtanIndex : Rat) / 4)) = q11EdgeS003G028082P07AtanRatio := by
  have hBridge1 : q11EdgeS003G028082P07AtanReduced = N3.frac (10114843266250000000) (31039856648466780227) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G028082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G028082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G028082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G028082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (31039856648466780227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (124159426593867120908 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((10114843266250000000 : Int) * 4 - (1 : Int) * 31039856648466780227) * (124159426593867120908 : Int) = (9419516416533219773 : Int) * 31039856648466780227 * 4 := rfl
  have hBridge16 : (q11EdgeS003G028082P07AtanReduced - ((q11EdgeS003G028082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (9419516416533219773) (124159426593867120908) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (31039856648466780227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31039856648466780227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10114843266250000000 : Int) * (1 : Int) * (31039856648466780227 : Int) = (2528710816562500000 : Int) * 31039856648466780227 * 4 := rfl
  have hBridge22 : (q11EdgeS003G028082P07AtanReduced * ((q11EdgeS003G028082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (2528710816562500000) (31039856648466780227) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (31039856648466780227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31039856648466780227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 31039856648466780227 + (2528710816562500000 : Int) * 1) * (31039856648466780227 : Int) = (33568567465029280227 : Int) * 1 * 31039856648466780227 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G028082P07AtanReduced * ((q11EdgeS003G028082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (33568567465029280227) (31039856648466780227) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (124159426593867120908 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (31039856648466780227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (134274269860117120908 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33568567465029280227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (9419516416533219773 : Int) * 31039856648466780227 * (134274269860117120908 : Int) = (9419516416533219773 : Int) * 124159426593867120908 * (33568567465029280227 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G028082P07AtanReduced - ((q11EdgeS003G028082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G028082P07AtanReduced * ((q11EdgeS003G028082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (9419516416533219773) (134274269860117120908) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G028082P07AtanRatio = N3.frac (9419516416533219773) (134274269860117120908) := rfl
  have hInt35 : (134274269860117120908 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (134274269860117120908 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (9419516416533219773 : Int) * 134274269860117120908 = (9419516416533219773 : Int) * 134274269860117120908 := rfl
  have hBridge38 : ((q11EdgeS003G028082P07AtanReduced - ((q11EdgeS003G028082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G028082P07AtanReduced * ((q11EdgeS003G028082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G028082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G028082P07AtanDown_exact : rdn q11EdgeS003G028082P07AtanRatio = q11EdgeS003G028082P07AtanDown := by
  have hBridge1 : q11EdgeS003G028082P07AtanRatio = N3.frac (9419516416533219773) (134274269860117120908) := rfl
  have hInt2 : 0 < (134274269860117120908 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (77132185032 : Int) * 134274269860117120908 ≤ (9419516416533219773 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 117940384322607365792 rfl
  have hInt4 : (9419516416533219773 : Int) * 1099511627776 < ((77132185032 : Int)+1) * 134274269860117120908 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16333885537509755115 rfl
  have hBridge5 : (rdn q11EdgeS003G028082P07AtanRatio) = N3.frac (77132185032) 1099511627776 := root129_rdn_cert (77132185032 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G028082P07AtanDown = N3.frac (9641523129) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (77132185032 : Int) * 137438953472 = (9641523129 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G028082P07AtanRatio) = q11EdgeS003G028082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G028082P07AtanUp_exact : rup q11EdgeS003G028082P07AtanRatio = q11EdgeS003G028082P07AtanUp := by
  have hBridge1 : q11EdgeS003G028082P07AtanRatio = N3.frac (9419516416533219773) (134274269860117120908) := rfl
  have hInt2 : 0 < (134274269860117120908 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((77132185033 : Int)-1) * 134274269860117120908 < (9419516416533219773 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117940384322607365791 rfl
  have hInt4 : (9419516416533219773 : Int) * 1099511627776 ≤ (77132185033 : Int) * 134274269860117120908 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16333885537509755116 rfl
  have hBridge5 : (rup q11EdgeS003G028082P07AtanRatio) = N3.frac (77132185033) 1099511627776 := root129_rup_cert (77132185033 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G028082P07AtanUp = N3.frac (77132185033) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (77132185033 : Int) * 1099511627776 = (77132185033 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G028082P07AtanRatio) = q11EdgeS003G028082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G028082P07AtanH0 : Rat := ((132053580814385352564443973050000498745752633992779525729144475246690013691206245541381422054582674042326934938059 : Rat) / (55 * 2 ^ 370))
def q11EdgeS003G028082P07AtanH1 : Rat := ((6981707677585553740213008543517102241321764811020559890760673683925935038103773965082224463 : Rat) / (165 * 2 ^ 296))
def q11EdgeS003G028082P07AtanH2 : Rat := ((73880234303976745761520271828775381276902373283097534097419900772779 : Rat) / (55 * 2 ^ 222))
def q11EdgeS003G028082P07AtanH3 : Rat := ((3909968557273493871035735576518212831260598951 : Rat) / (77 * 2 ^ 148))
def q11EdgeS003G028082P07AtanH4 : Rat := ((206947494532041011846855 : Rat) / (99 * 2 ^ 74))
def q11EdgeS003G028082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G028082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G028082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G028082P07AtanP1 : Rat := ((92958968247041950641 : Rat) / (1 * 2 ^ 74))
def q11EdgeS003G028082P07AtanP2 : Rat := ((8641369777554553629618322352510280310881 : Rat) / (1 * 2 ^ 148))
def q11EdgeS003G028082P07AtanP3 : Rat := ((803292818762641715167234667233644853368288601813738137224721 : Rat) / (1 * 2 ^ 222))
def q11EdgeS003G028082P07AtanP4 : Rat := ((74673271632433235678726375372974608170825584231100460822564848219896810006996161 : Rat) / (1 * 2 ^ 296))
def q11EdgeS003G028082P07AtanP5 : Rat := ((6941550286582099602416740312324176024399545135203581618229567383238664017703840358383548470438489201 : Rat) / (1 * 2 ^ 370))
def q11EdgeS003G028082P07AtanP6 : Rat := ((645279352675630349583704939932035169227828552848653458088205452649410396081312296336459693961872795384600864820053527841 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS003G028082P07AtanH6_exact : hsum (-q11EdgeS003G028082P07AtanDown ^ 2) 6 0 = q11EdgeS003G028082P07AtanH6 := by
  have hBridge1 : q11EdgeS003G028082P07AtanDown = N3.frac (9641523129) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9641523129 : Int) * (9641523129 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (92958968247041950641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G028082P07AtanDown * q11EdgeS003G028082P07AtanDown) = N3.frac (92958968247041950641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P07AtanDown ^ 2) = (q11EdgeS003G028082P07AtanDown * q11EdgeS003G028082P07AtanDown) := pow_two q11EdgeS003G028082P07AtanDown
  have hBridge8 : (q11EdgeS003G028082P07AtanDown ^ 2) = N3.frac (92958968247041950641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P07AtanDown ^ 2)) = N3.frac (-92958968247041950641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (92958968247041950641) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G028082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G028082P07AtanH5_exact : hsum (-q11EdgeS003G028082P07AtanDown ^ 2) 5 1 = q11EdgeS003G028082P07AtanH5 := by
  have hBridge1 : q11EdgeS003G028082P07AtanDown = N3.frac (9641523129) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9641523129 : Int) * (9641523129 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (92958968247041950641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G028082P07AtanDown * q11EdgeS003G028082P07AtanDown) = N3.frac (92958968247041950641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P07AtanDown ^ 2) = (q11EdgeS003G028082P07AtanDown * q11EdgeS003G028082P07AtanDown) := pow_two q11EdgeS003G028082P07AtanDown
  have hBridge8 : (q11EdgeS003G028082P07AtanDown ^ 2) = N3.frac (92958968247041950641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P07AtanDown ^ 2)) = N3.frac (-92958968247041950641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (92958968247041950641) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-92958968247041950641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G028082P07AtanDown ^ 2)) * q11EdgeS003G028082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G028082P07AtanDown ^ 2)) * q11EdgeS003G028082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G028082P07AtanDown ^ 2)) * q11EdgeS003G028082P07AtanH6)) = q11EdgeS003G028082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082P07AtanDown ^ 2) 5 0 q11EdgeS003G028082P07AtanH6 q11EdgeS003G028082P07AtanH5 q11EdgeS003G028082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e0526ad6fd24fcb6 : q11EdgeS003G028082P07AtanH4 = N3.frac (206947494532041011846855) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G028082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P07AtanH4_exact : hsum (-q11EdgeS003G028082P07AtanDown ^ 2) 4 2 = q11EdgeS003G028082P07AtanH4 := by
  have hBridge1 : q11EdgeS003G028082P07AtanDown = N3.frac (9641523129) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9641523129 : Int) * (9641523129 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (92958968247041950641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G028082P07AtanDown * q11EdgeS003G028082P07AtanDown) = N3.frac (92958968247041950641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P07AtanDown ^ 2) = (q11EdgeS003G028082P07AtanDown * q11EdgeS003G028082P07AtanDown) := pow_two q11EdgeS003G028082P07AtanDown
  have hBridge8 : (q11EdgeS003G028082P07AtanDown ^ 2) = N3.frac (92958968247041950641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P07AtanDown ^ 2)) = N3.frac (-92958968247041950641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (92958968247041950641) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P07AtanH4 = N3.frac (206947494532041011846855) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_e0526ad6fd24fcb6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-92958968247041950641 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-92958968247041950641 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G028082P07AtanDown ^ 2)) * q11EdgeS003G028082P07AtanH5) = N3.frac (-92958968247041950641) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-92958968247041950641 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (206947494532041011846855 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G028082P07AtanDown ^ 2)) * q11EdgeS003G028082P07AtanH5)) = N3.frac (206947494532041011846855) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (206947494532041011846855 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (206947494532041011846855 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G028082P07AtanDown ^ 2)) * q11EdgeS003G028082P07AtanH5)) = q11EdgeS003G028082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082P07AtanDown ^ 2) 4 1 q11EdgeS003G028082P07AtanH5 q11EdgeS003G028082P07AtanH4 q11EdgeS003G028082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c0406da2101f6b57 : q11EdgeS003G028082P07AtanH3 = N3.frac (3909968557273493871035735576518212831260598951) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G028082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P07AtanH3_exact : hsum (-q11EdgeS003G028082P07AtanDown ^ 2) 3 3 = q11EdgeS003G028082P07AtanH3 := by
  have hBridge1 : q11EdgeS003G028082P07AtanDown = N3.frac (9641523129) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9641523129 : Int) * (9641523129 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (92958968247041950641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G028082P07AtanDown * q11EdgeS003G028082P07AtanDown) = N3.frac (92958968247041950641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P07AtanDown ^ 2) = (q11EdgeS003G028082P07AtanDown * q11EdgeS003G028082P07AtanDown) := pow_two q11EdgeS003G028082P07AtanDown
  have hBridge8 : (q11EdgeS003G028082P07AtanDown ^ 2) = N3.frac (92958968247041950641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P07AtanDown ^ 2)) = N3.frac (-92958968247041950641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (92958968247041950641) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P07AtanH3 = N3.frac (3909968557273493871035735576518212831260598951) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_c0406da2101f6b57
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082P07AtanH4 = N3.frac (206947494532041011846855) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_e0526ad6fd24fcb6
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-92958968247041950641 : Int) * (206947494532041011846855 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-2137513952556543124935834209699827684564895 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082P07AtanDown ^ 2)) * q11EdgeS003G028082P07AtanH4) = N3.frac (-2137513952556543124935834209699827684564895) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-2137513952556543124935834209699827684564895 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3909968557273493871035735576518212831260598951 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G028082P07AtanDown ^ 2)) * q11EdgeS003G028082P07AtanH4)) = N3.frac (3909968557273493871035735576518212831260598951) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3909968557273493871035735576518212831260598951 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3909968557273493871035735576518212831260598951 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G028082P07AtanDown ^ 2)) * q11EdgeS003G028082P07AtanH4)) = q11EdgeS003G028082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082P07AtanDown ^ 2) 3 2 q11EdgeS003G028082P07AtanH4 q11EdgeS003G028082P07AtanH3 q11EdgeS003G028082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_88dea049c7f7e85f : q11EdgeS003G028082P07AtanH2 = N3.frac (73880234303976745761520271828775381276902373283097534097419900772779) (((55 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G028082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P07AtanH2_exact : hsum (-q11EdgeS003G028082P07AtanDown ^ 2) 2 4 = q11EdgeS003G028082P07AtanH2 := by
  have hBridge1 : q11EdgeS003G028082P07AtanDown = N3.frac (9641523129) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9641523129 : Int) * (9641523129 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (92958968247041950641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G028082P07AtanDown * q11EdgeS003G028082P07AtanDown) = N3.frac (92958968247041950641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P07AtanDown ^ 2) = (q11EdgeS003G028082P07AtanDown * q11EdgeS003G028082P07AtanDown) := pow_two q11EdgeS003G028082P07AtanDown
  have hBridge8 : (q11EdgeS003G028082P07AtanDown ^ 2) = N3.frac (92958968247041950641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P07AtanDown ^ 2)) = N3.frac (-92958968247041950641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (92958968247041950641) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P07AtanH2 = N3.frac (73880234303976745761520271828775381276902373283097534097419900772779) (((55 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_88dea049c7f7e85f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082P07AtanH3 = N3.frac (3909968557273493871035735576518212831260598951) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_c0406da2101f6b57
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-92958968247041950641 : Int) * (3909968557273493871035735576518212831260598951 : Int) * (((11 * 2 ^ 222 : Nat) : Int) : Int) = (-51923806137502734762803932105720615119954775777808045123005482513 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082P07AtanDown ^ 2)) * q11EdgeS003G028082P07AtanH3) = N3.frac (-51923806137502734762803932105720615119954775777808045123005482513) (((11 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 222 : Nat) : Int) + (-51923806137502734762803932105720615119954775777808045123005482513 : Int) * 5) * (((55 * 2 ^ 222 : Nat) : Int) : Int) = (73880234303976745761520271828775381276902373283097534097419900772779 : Int) * 5 * ((11 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G028082P07AtanDown ^ 2)) * q11EdgeS003G028082P07AtanH3)) = N3.frac (73880234303976745761520271828775381276902373283097534097419900772779) (((55 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (73880234303976745761520271828775381276902373283097534097419900772779 : Int) * ((55 * 2 ^ 222 : Nat) : Int) = (73880234303976745761520271828775381276902373283097534097419900772779 : Int) * ((55 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G028082P07AtanDown ^ 2)) * q11EdgeS003G028082P07AtanH3)) = q11EdgeS003G028082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082P07AtanDown ^ 2) 2 3 q11EdgeS003G028082P07AtanH3 q11EdgeS003G028082P07AtanH2 q11EdgeS003G028082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2d48b3f6dd50bb4c : q11EdgeS003G028082P07AtanH1 = N3.frac (6981707677585553740213008543517102241321764811020559890760673683925935038103773965082224463) (((165 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G028082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P07AtanH1_exact : hsum (-q11EdgeS003G028082P07AtanDown ^ 2) 1 5 = q11EdgeS003G028082P07AtanH1 := by
  have hBridge1 : q11EdgeS003G028082P07AtanDown = N3.frac (9641523129) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9641523129 : Int) * (9641523129 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (92958968247041950641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G028082P07AtanDown * q11EdgeS003G028082P07AtanDown) = N3.frac (92958968247041950641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P07AtanDown ^ 2) = (q11EdgeS003G028082P07AtanDown * q11EdgeS003G028082P07AtanDown) := pow_two q11EdgeS003G028082P07AtanDown
  have hBridge8 : (q11EdgeS003G028082P07AtanDown ^ 2) = N3.frac (92958968247041950641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P07AtanDown ^ 2)) = N3.frac (-92958968247041950641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (92958968247041950641) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P07AtanH1 = N3.frac (6981707677585553740213008543517102241321764811020559890760673683925935038103773965082224463) (((165 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_2d48b3f6dd50bb4c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082P07AtanH2 = N3.frac (73880234303976745761520271828775381276902373283097534097419900772779) (((55 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_88dea049c7f7e85f
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-92958968247041950641 : Int) * (73880234303976745761520271828775381276902373283097534097419900772779 : Int) * (((55 * 2 ^ 296 : Nat) : Int) : Int) = (-6867830354747393778257836796711729097552597402031990267019703576583559944231987474401339 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((55 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082P07AtanDown ^ 2)) * q11EdgeS003G028082P07AtanH2) = N3.frac (-6867830354747393778257836796711729097552597402031990267019703576583559944231987474401339) (((55 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 296 : Nat) : Int) + (-6867830354747393778257836796711729097552597402031990267019703576583559944231987474401339 : Int) * 3) * (((165 * 2 ^ 296 : Nat) : Int) : Int) = (6981707677585553740213008543517102241321764811020559890760673683925935038103773965082224463 : Int) * 3 * ((55 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G028082P07AtanDown ^ 2)) * q11EdgeS003G028082P07AtanH2)) = N3.frac (6981707677585553740213008543517102241321764811020559890760673683925935038103773965082224463) (((165 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (6981707677585553740213008543517102241321764811020559890760673683925935038103773965082224463 : Int) * ((165 * 2 ^ 296 : Nat) : Int) = (6981707677585553740213008543517102241321764811020559890760673683925935038103773965082224463 : Int) * ((165 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G028082P07AtanDown ^ 2)) * q11EdgeS003G028082P07AtanH2)) = q11EdgeS003G028082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082P07AtanDown ^ 2) 1 4 q11EdgeS003G028082P07AtanH2 q11EdgeS003G028082P07AtanH1 q11EdgeS003G028082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ed3bd102c967afb0 : q11EdgeS003G028082P07AtanH0 = N3.frac (132053580814385352564443973050000498745752633992779525729144475246690013691206245541381422054582674042326934938059) (((55 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G028082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P07AtanH0_exact : hsum (-q11EdgeS003G028082P07AtanDown ^ 2) 0 6 = q11EdgeS003G028082P07AtanH0 := by
  have hBridge1 : q11EdgeS003G028082P07AtanDown = N3.frac (9641523129) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9641523129 : Int) * (9641523129 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (92958968247041950641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G028082P07AtanDown * q11EdgeS003G028082P07AtanDown) = N3.frac (92958968247041950641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P07AtanDown ^ 2) = (q11EdgeS003G028082P07AtanDown * q11EdgeS003G028082P07AtanDown) := pow_two q11EdgeS003G028082P07AtanDown
  have hBridge8 : (q11EdgeS003G028082P07AtanDown ^ 2) = N3.frac (92958968247041950641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P07AtanDown ^ 2)) = N3.frac (-92958968247041950641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (92958968247041950641) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P07AtanH0 = N3.frac (132053580814385352564443973050000498745752633992779525729144475246690013691206245541381422054582674042326934938059) (((55 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_ed3bd102c967afb0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082P07AtanH1 = N3.frac (6981707677585553740213008543517102241321764811020559890760673683925935038103773965082224463) (((165 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_2d48b3f6dd50bb4c
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-92958968247041950641 : Int) * (6981707677585553740213008543517102241321764811020559890760673683925935038103773965082224463 : Int) * (((55 * 2 ^ 370 : Nat) : Int) : Int) = (-216337447436934830291574161174962636045807161737049389090152270003998603248501994494105534447499312431642910261 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((165 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082P07AtanDown ^ 2)) * q11EdgeS003G028082P07AtanH1) = N3.frac (-216337447436934830291574161174962636045807161737049389090152270003998603248501994494105534447499312431642910261) (((55 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 370 : Nat) : Int) + (-216337447436934830291574161174962636045807161737049389090152270003998603248501994494105534447499312431642910261 : Int) * 1) * (((55 * 2 ^ 370 : Nat) : Int) : Int) = (132053580814385352564443973050000498745752633992779525729144475246690013691206245541381422054582674042326934938059 : Int) * 1 * ((55 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G028082P07AtanDown ^ 2)) * q11EdgeS003G028082P07AtanH1)) = N3.frac (132053580814385352564443973050000498745752633992779525729144475246690013691206245541381422054582674042326934938059) (((55 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (132053580814385352564443973050000498745752633992779525729144475246690013691206245541381422054582674042326934938059 : Int) * ((55 * 2 ^ 370 : Nat) : Int) = (132053580814385352564443973050000498745752633992779525729144475246690013691206245541381422054582674042326934938059 : Int) * ((55 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G028082P07AtanDown ^ 2)) * q11EdgeS003G028082P07AtanH1)) = q11EdgeS003G028082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082P07AtanDown ^ 2) 0 5 q11EdgeS003G028082P07AtanH1 q11EdgeS003G028082P07AtanH0 q11EdgeS003G028082P07AtanH1_exact hBridge33
theorem q11EdgeS003G028082P07AtanP0_exact : (q11EdgeS003G028082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G028082P07AtanP0 := by
  have hBridge1 : q11EdgeS003G028082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G028082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e3012bf4b0cffb53 : q11EdgeS003G028082P07AtanP1 = N3.frac (92958968247041950641) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G028082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P07AtanP1_exact : (q11EdgeS003G028082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G028082P07AtanP1 := by
  have hBridge1 : q11EdgeS003G028082P07AtanP1 = N3.frac (92958968247041950641) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_e3012bf4b0cffb53
  have hBridge2 : q11EdgeS003G028082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G028082P07AtanDown = N3.frac (9641523129) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9641523129 : Int) * (9641523129 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (92958968247041950641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G028082P07AtanDown * q11EdgeS003G028082P07AtanDown) = N3.frac (92958968247041950641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P07AtanDown ^ 2) = (q11EdgeS003G028082P07AtanDown * q11EdgeS003G028082P07AtanDown) := pow_two q11EdgeS003G028082P07AtanDown
  have hBridge10 : (q11EdgeS003G028082P07AtanDown ^ 2) = N3.frac (92958968247041950641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (92958968247041950641 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (92958968247041950641 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P07AtanP0 * (q11EdgeS003G028082P07AtanDown ^ 2)) = N3.frac (92958968247041950641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (92958968247041950641 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (92958968247041950641 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082P07AtanP0 * (q11EdgeS003G028082P07AtanDown ^ 2)) = q11EdgeS003G028082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P07AtanDown ^ 2) 0 q11EdgeS003G028082P07AtanP0 q11EdgeS003G028082P07AtanP1 q11EdgeS003G028082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_84ec7b2f0465de55 : q11EdgeS003G028082P07AtanP2 = N3.frac (8641369777554553629618322352510280310881) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G028082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P07AtanP2_exact : (q11EdgeS003G028082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G028082P07AtanP2 := by
  have hBridge1 : q11EdgeS003G028082P07AtanP2 = N3.frac (8641369777554553629618322352510280310881) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_84ec7b2f0465de55
  have hBridge2 : q11EdgeS003G028082P07AtanP1 = N3.frac (92958968247041950641) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_e3012bf4b0cffb53
  have hBridge3 : q11EdgeS003G028082P07AtanDown = N3.frac (9641523129) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9641523129 : Int) * (9641523129 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (92958968247041950641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G028082P07AtanDown * q11EdgeS003G028082P07AtanDown) = N3.frac (92958968247041950641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P07AtanDown ^ 2) = (q11EdgeS003G028082P07AtanDown * q11EdgeS003G028082P07AtanDown) := pow_two q11EdgeS003G028082P07AtanDown
  have hBridge10 : (q11EdgeS003G028082P07AtanDown ^ 2) = N3.frac (92958968247041950641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (92958968247041950641 : Int) * (92958968247041950641 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (8641369777554553629618322352510280310881 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P07AtanP1 * (q11EdgeS003G028082P07AtanDown ^ 2)) = N3.frac (8641369777554553629618322352510280310881) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8641369777554553629618322352510280310881 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (8641369777554553629618322352510280310881 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082P07AtanP1 * (q11EdgeS003G028082P07AtanDown ^ 2)) = q11EdgeS003G028082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P07AtanDown ^ 2) 1 q11EdgeS003G028082P07AtanP1 q11EdgeS003G028082P07AtanP2 q11EdgeS003G028082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a2fe1403ff24f987 : q11EdgeS003G028082P07AtanP3 = N3.frac (803292818762641715167234667233644853368288601813738137224721) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G028082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P07AtanP3_exact : (q11EdgeS003G028082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G028082P07AtanP3 := by
  have hBridge1 : q11EdgeS003G028082P07AtanP3 = N3.frac (803292818762641715167234667233644853368288601813738137224721) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_a2fe1403ff24f987
  have hBridge2 : q11EdgeS003G028082P07AtanP2 = N3.frac (8641369777554553629618322352510280310881) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_84ec7b2f0465de55
  have hBridge3 : q11EdgeS003G028082P07AtanDown = N3.frac (9641523129) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9641523129 : Int) * (9641523129 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (92958968247041950641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G028082P07AtanDown * q11EdgeS003G028082P07AtanDown) = N3.frac (92958968247041950641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P07AtanDown ^ 2) = (q11EdgeS003G028082P07AtanDown * q11EdgeS003G028082P07AtanDown) := pow_two q11EdgeS003G028082P07AtanDown
  have hBridge10 : (q11EdgeS003G028082P07AtanDown ^ 2) = N3.frac (92958968247041950641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8641369777554553629618322352510280310881 : Int) * (92958968247041950641 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (803292818762641715167234667233644853368288601813738137224721 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P07AtanP2 * (q11EdgeS003G028082P07AtanDown ^ 2)) = N3.frac (803292818762641715167234667233644853368288601813738137224721) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (803292818762641715167234667233644853368288601813738137224721 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (803292818762641715167234667233644853368288601813738137224721 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082P07AtanP2 * (q11EdgeS003G028082P07AtanDown ^ 2)) = q11EdgeS003G028082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P07AtanDown ^ 2) 2 q11EdgeS003G028082P07AtanP2 q11EdgeS003G028082P07AtanP3 q11EdgeS003G028082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c12b8b056efbf176 : q11EdgeS003G028082P07AtanP4 = N3.frac (74673271632433235678726375372974608170825584231100460822564848219896810006996161) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G028082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P07AtanP4_exact : (q11EdgeS003G028082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G028082P07AtanP4 := by
  have hBridge1 : q11EdgeS003G028082P07AtanP4 = N3.frac (74673271632433235678726375372974608170825584231100460822564848219896810006996161) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_c12b8b056efbf176
  have hBridge2 : q11EdgeS003G028082P07AtanP3 = N3.frac (803292818762641715167234667233644853368288601813738137224721) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_a2fe1403ff24f987
  have hBridge3 : q11EdgeS003G028082P07AtanDown = N3.frac (9641523129) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9641523129 : Int) * (9641523129 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (92958968247041950641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G028082P07AtanDown * q11EdgeS003G028082P07AtanDown) = N3.frac (92958968247041950641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P07AtanDown ^ 2) = (q11EdgeS003G028082P07AtanDown * q11EdgeS003G028082P07AtanDown) := pow_two q11EdgeS003G028082P07AtanDown
  have hBridge10 : (q11EdgeS003G028082P07AtanDown ^ 2) = N3.frac (92958968247041950641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (803292818762641715167234667233644853368288601813738137224721 : Int) * (92958968247041950641 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (74673271632433235678726375372974608170825584231100460822564848219896810006996161 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P07AtanP3 * (q11EdgeS003G028082P07AtanDown ^ 2)) = N3.frac (74673271632433235678726375372974608170825584231100460822564848219896810006996161) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74673271632433235678726375372974608170825584231100460822564848219896810006996161 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (74673271632433235678726375372974608170825584231100460822564848219896810006996161 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082P07AtanP3 * (q11EdgeS003G028082P07AtanDown ^ 2)) = q11EdgeS003G028082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P07AtanDown ^ 2) 3 q11EdgeS003G028082P07AtanP3 q11EdgeS003G028082P07AtanP4 q11EdgeS003G028082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ab299c3626a21ab6 : q11EdgeS003G028082P07AtanP5 = N3.frac (6941550286582099602416740312324176024399545135203581618229567383238664017703840358383548470438489201) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G028082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P07AtanP5_exact : (q11EdgeS003G028082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G028082P07AtanP5 := by
  have hBridge1 : q11EdgeS003G028082P07AtanP5 = N3.frac (6941550286582099602416740312324176024399545135203581618229567383238664017703840358383548470438489201) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_ab299c3626a21ab6
  have hBridge2 : q11EdgeS003G028082P07AtanP4 = N3.frac (74673271632433235678726375372974608170825584231100460822564848219896810006996161) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_c12b8b056efbf176
  have hBridge3 : q11EdgeS003G028082P07AtanDown = N3.frac (9641523129) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9641523129 : Int) * (9641523129 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (92958968247041950641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G028082P07AtanDown * q11EdgeS003G028082P07AtanDown) = N3.frac (92958968247041950641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P07AtanDown ^ 2) = (q11EdgeS003G028082P07AtanDown * q11EdgeS003G028082P07AtanDown) := pow_two q11EdgeS003G028082P07AtanDown
  have hBridge10 : (q11EdgeS003G028082P07AtanDown ^ 2) = N3.frac (92958968247041950641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (74673271632433235678726375372974608170825584231100460822564848219896810006996161 : Int) * (92958968247041950641 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (6941550286582099602416740312324176024399545135203581618229567383238664017703840358383548470438489201 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P07AtanP4 * (q11EdgeS003G028082P07AtanDown ^ 2)) = N3.frac (6941550286582099602416740312324176024399545135203581618229567383238664017703840358383548470438489201) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6941550286582099602416740312324176024399545135203581618229567383238664017703840358383548470438489201 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (6941550286582099602416740312324176024399545135203581618229567383238664017703840358383548470438489201 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082P07AtanP4 * (q11EdgeS003G028082P07AtanDown ^ 2)) = q11EdgeS003G028082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P07AtanDown ^ 2) 4 q11EdgeS003G028082P07AtanP4 q11EdgeS003G028082P07AtanP5 q11EdgeS003G028082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4c12efb6135d2b62 : q11EdgeS003G028082P07AtanP6 = N3.frac (645279352675630349583704939932035169227828552848653458088205452649410396081312296336459693961872795384600864820053527841) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS003G028082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P07AtanP6_exact : (q11EdgeS003G028082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G028082P07AtanP6 := by
  have hBridge1 : q11EdgeS003G028082P07AtanP6 = N3.frac (645279352675630349583704939932035169227828552848653458088205452649410396081312296336459693961872795384600864820053527841) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_4c12efb6135d2b62
  have hBridge2 : q11EdgeS003G028082P07AtanP5 = N3.frac (6941550286582099602416740312324176024399545135203581618229567383238664017703840358383548470438489201) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_ab299c3626a21ab6
  have hBridge3 : q11EdgeS003G028082P07AtanDown = N3.frac (9641523129) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9641523129 : Int) * (9641523129 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (92958968247041950641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G028082P07AtanDown * q11EdgeS003G028082P07AtanDown) = N3.frac (92958968247041950641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P07AtanDown ^ 2) = (q11EdgeS003G028082P07AtanDown * q11EdgeS003G028082P07AtanDown) := pow_two q11EdgeS003G028082P07AtanDown
  have hBridge10 : (q11EdgeS003G028082P07AtanDown ^ 2) = N3.frac (92958968247041950641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6941550286582099602416740312324176024399545135203581618229567383238664017703840358383548470438489201 : Int) * (92958968247041950641 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (645279352675630349583704939932035169227828552848653458088205452649410396081312296336459693961872795384600864820053527841 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P07AtanP5 * (q11EdgeS003G028082P07AtanDown ^ 2)) = N3.frac (645279352675630349583704939932035169227828552848653458088205452649410396081312296336459693961872795384600864820053527841) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (645279352675630349583704939932035169227828552848653458088205452649410396081312296336459693961872795384600864820053527841 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (645279352675630349583704939932035169227828552848653458088205452649410396081312296336459693961872795384600864820053527841 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082P07AtanP5 * (q11EdgeS003G028082P07AtanDown ^ 2)) = q11EdgeS003G028082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P07AtanDown ^ 2) 5 q11EdgeS003G028082P07AtanP5 q11EdgeS003G028082P07AtanP6 q11EdgeS003G028082P07AtanP5_exact hBridge19
def q11EdgeS003G028082P07AtanSeries : QI := ⟨((312650308144199464752960527888470325221361136579009991203734001991253006608276020384879681885228991111958428116467298041510144304440590667066424417 : Rat) / (715 * 2 ^ 481)), ((312650308148260224801793903209833706900622522197630971411135218776633436226910943210838439010140564442896425845868964156050892337077480781014057887 : Rat) / (715 * 2 ^ 481))⟩
def q11EdgeS003G028082P07AtanShifted : QI := ⟨((134111372261326961116322652995277201270188600506534522150815976690684279002045555770809120382850312069085267726459268157761680783695688241464890807152646274098321 : Rat) / (68187713623046875 * 2 ^ 481)), ((134111372261714225373540210537626741929235989889452826197622522660971816301210529194813419575082072380639420518833235629080674643525029467606688319249314946276207 : Rat) / (68187713623046875 * 2 ^ 481))⟩
def q11EdgeS003G028082P07AtanPositive : QI := ⟨((534623421696904450803337723523772170486948160631418878488730354858675336634535454991725910657885365165475647634911901777579937858222836070343512413810204287116433 : Rat) / (68187713623046875 * 2 ^ 481)), ((534623421697291715062683930027642797309933921691070308135026349063526181097763211872658597294857547171199816586048225777542803269329152675828576701620498985442159 : Rat) / (68187713623046875 * 2 ^ 481))⟩
def q11EdgeS003G028082P07AtanValue : QI := ⟨((690372953999 : Rat) / 549755813888), ((43148309625 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_cbce125aa7ed7fba : q11EdgeS003G028082P07AtanSeries.lo = N3.frac (312650308144199464752960527888470325221361136579009991203734001991253006608276020384879681885228991111958428116467298041510144304440590667066424417) (((715 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G028082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d7b91bcc8e9d2887 : q11EdgeS003G028082P07AtanSeries.hi = N3.frac (312650308148260224801793903209833706900622522197630971411135218776633436226910943210838439010140564442896425845868964156050892337077480781014057887) (((715 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G028082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P07AtanSeries_exact : atser q11EdgeS003G028082P07AtanRatio = q11EdgeS003G028082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G028082P07AtanRatio q11EdgeS003G028082P07AtanDown q11EdgeS003G028082P07AtanUp q11EdgeS003G028082P07AtanH0 q11EdgeS003G028082P07AtanP6 q11EdgeS003G028082P07AtanSeries
    q11EdgeS003G028082P07AtanDown_exact q11EdgeS003G028082P07AtanUp_exact q11EdgeS003G028082P07AtanH0_exact q11EdgeS003G028082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082P07AtanDown = N3.frac (9641523129) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G028082P07AtanUp = N3.frac (77132185033) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G028082P07AtanH0 = N3.frac (132053580814385352564443973050000498745752633992779525729144475246690013691206245541381422054582674042326934938059) (((55 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_ed3bd102c967afb0
  have hBridge7 : q11EdgeS003G028082P07AtanP6 = N3.frac (645279352675630349583704939932035169227828552848653458088205452649410396081312296336459693961872795384600864820053527841) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_4c12efb6135d2b62
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (9641523129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9641523129 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G028082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (9641523129 : Int) * (132053580814385352564443973050000498745752633992779525729144475246690013691206245541381422054582674042326934938059 : Int) * (((55 * 2 ^ 407 : Nat) : Int) : Int) = (1273197653689167032668906029186232482118709511154055416315197047473529747697091680296482107350169552221763068184974030866611 : Int) * 137438953472 * ((55 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G028082P07AtanDown * q11EdgeS003G028082P07AtanH0) = N3.frac (1273197653689167032668906029186232482118709511154055416315197047473529747697091680296482107350169552221763068184974030866611) (((55 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (9641523129 : Int) * (645279352675630349583704939932035169227828552848653458088205452649410396081312296336459693961872795384600864820053527841 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (6221475803488238050165646699866272772151538062736891152663264993823204662031023469800078105309658200856513688595948511697046934489 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G028082P07AtanDown * q11EdgeS003G028082P07AtanP6) = N3.frac (6221475803488238050165646699866272772151538062736891152663264993823204662031023469800078105309658200856513688595948511697046934489) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (6221475803488238050165646699866272772151538062736891152663264993823204662031023469800078105309658200856513688595948511697046934489 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (6221475803488238050165646699866272772151538062736891152663264993823204662031023469800078105309658200856513688595948511697046934489 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G028082P07AtanDown * q11EdgeS003G028082P07AtanP6) / (13 : Rat)) = N3.frac (6221475803488238050165646699866272772151538062736891152663264993823204662031023469800078105309658200856513688595948511697046934489) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((1273197653689167032668906029186232482118709511154055416315197047473529747697091680296482107350169552221763068184974030866611 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (6221475803488238050165646699866272772151538062736891152663264993823204662031023469800078105309658200856513688595948511697046934489 : Int) * ((55 * 2 ^ 407 : Nat) : Int)) * (((715 * 2 ^ 481 : Nat) : Int) : Int) = (312650308144199464752960527888470325221361136579009991203734001991253006608276020384879681885228991111958428116467298041510144304440590667066424417 : Int) * ((55 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G028082P07AtanDown * q11EdgeS003G028082P07AtanH0) - ((q11EdgeS003G028082P07AtanDown * q11EdgeS003G028082P07AtanP6) / (13 : Rat))) = N3.frac (312650308144199464752960527888470325221361136579009991203734001991253006608276020384879681885228991111958428116467298041510144304440590667066424417) (((715 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((1273197653689167032668906029186232482118709511154055416315197047473529747697091680296482107350169552221763068184974030866611 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (6221475803488238050165646699866272772151538062736891152663264993823204662031023469800078105309658200856513688595948511697046934489 : Int) * ((55 * 2 ^ 407 : Nat) : Int)) * (((715 * 2 ^ 481 : Nat) : Int) : Int) = (312650308144200149115298911594655843442498121869014927872920903049279799567425340937392505297810669120550012178869392258015889858776877342229218207 : Int) * ((55 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G028082P07AtanDown * q11EdgeS003G028082P07AtanH0) + ((q11EdgeS003G028082P07AtanDown * q11EdgeS003G028082P07AtanP6) / (13 : Rat))) = N3.frac (312650308144200149115298911594655843442498121869014927872920903049279799567425340937392505297810669120550012178869392258015889858776877342229218207) (((715 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((77132185033 : Int) * 137438953472 - (9641523129 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS003G028082P07AtanUp - q11EdgeS003G028082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((312650308144200149115298911594655843442498121869014927872920903049279799567425340937392505297810669120550012178869392258015889858776877342229218207 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 481 : Nat) : Int)) * (((715 * 2 ^ 481 : Nat) : Int) : Int) = (312650308148260224801793903209833706900622522197630971411135218776633436226910943210838439010140564442896425845868964156050892337077480781014057887 : Int) * ((715 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G028082P07AtanDown * q11EdgeS003G028082P07AtanH0) + ((q11EdgeS003G028082P07AtanDown * q11EdgeS003G028082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G028082P07AtanUp - q11EdgeS003G028082P07AtanDown)) = N3.frac (312650308148260224801793903209833706900622522197630971411135218776633436226910943210838439010140564442896425845868964156050892337077480781014057887) (((715 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G028082P07AtanSeries.lo = N3.frac (312650308144199464752960527888470325221361136579009991203734001991253006608276020384879681885228991111958428116467298041510144304440590667066424417) (((715 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_cbce125aa7ed7fba
  have hBridge52 : q11EdgeS003G028082P07AtanSeries.hi = N3.frac (312650308148260224801793903209833706900622522197630971411135218776633436226910943210838439010140564442896425845868964156050892337077480781014057887) (((715 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d7b91bcc8e9d2887
  have hInt53 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (312650308144199464752960527888470325221361136579009991203734001991253006608276020384879681885228991111958428116467298041510144304440590667066424417 : Int) * ((715 * 2 ^ 481 : Nat) : Int) = (312650308144199464752960527888470325221361136579009991203734001991253006608276020384879681885228991111958428116467298041510144304440590667066424417 : Int) * ((715 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G028082P07AtanDown * q11EdgeS003G028082P07AtanH0) - ((q11EdgeS003G028082P07AtanDown * q11EdgeS003G028082P07AtanP6) / (13 : Rat))) = q11EdgeS003G028082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (312650308148260224801793903209833706900622522197630971411135218776633436226910943210838439010140564442896425845868964156050892337077480781014057887 : Int) * ((715 * 2 ^ 481 : Nat) : Int) = (312650308148260224801793903209833706900622522197630971411135218776633436226910943210838439010140564442896425845868964156050892337077480781014057887 : Int) * ((715 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G028082P07AtanDown * q11EdgeS003G028082P07AtanH0) + ((q11EdgeS003G028082P07AtanDown * q11EdgeS003G028082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G028082P07AtanUp - q11EdgeS003G028082P07AtanDown)) = q11EdgeS003G028082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d99068af2013c033 : q11EdgeS003G028082P07AtanShifted.lo = N3.frac (134111372261326961116322652995277201270188600506534522150815976690684279002045555770809120382850312069085267726459268157761680783695688241464890807152646274098321) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G028082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cabc4dad64de2a52 : q11EdgeS003G028082P07AtanShifted.hi = N3.frac (134111372261714225373540210537626741929235989889452826197622522660971816301210529194813419575082072380639420518833235629080674643525029467606688319249314946276207) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G028082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P07AtanShifted_exact : atanS q11EdgeS003G028082P07AtanReduced = q11EdgeS003G028082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G028082P07AtanReduced q11EdgeS003G028082P07AtanRatio q11EdgeS003G028082P07AtanIndex q11EdgeS003G028082P07AtanSeries q11EdgeS003G028082P07AtanShifted
    q11EdgeS003G028082P07AtanIndex_exact q11EdgeS003G028082P07AtanRatio_exact q11EdgeS003G028082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G028082P07AtanSeries.lo = N3.frac (312650308144199464752960527888470325221361136579009991203734001991253006608276020384879681885228991111958428116467298041510144304440590667066424417) (((715 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_cbce125aa7ed7fba
  have hBridge9 : q11EdgeS003G028082P07AtanSeries.hi = N3.frac (312650308148260224801793903209833706900622522197630971411135218776633436226910943210838439010140564442896425845868964156050892337077480781014057887) (((715 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d7b91bcc8e9d2887
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt12 : (((68187713623046875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : ((244978663126864154172 : Int) * ((715 * 2 ^ 481 : Nat) : Int) + (312650308144199464752960527888470325221361136579009991203734001991253006608276020384879681885228991111958428116467298041510144304440590667066424417 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 481 : Nat) : Int) : Int) = (134111372261326961116322652995277201270188600506534522150815976690684279002045555770809120382850312069085267726459268157761680783695688241464890807152646274098321 : Int) * 1000000000000000000000 * ((715 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G028082P07AtanSeries.lo) = N3.frac (134111372261326961116322652995277201270188600506534522150815976690684279002045555770809120382850312069085267726459268157761680783695688241464890807152646274098321) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt17 : (((68187713623046875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt18 : ((244978663126864154174 : Int) * ((715 * 2 ^ 481 : Nat) : Int) + (312650308148260224801793903209833706900622522197630971411135218776633436226910943210838439010140564442896425845868964156050892337077480781014057887 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 481 : Nat) : Int) : Int) = (134111372261714225373540210537626741929235989889452826197622522660971816301210529194813419575082072380639420518833235629080674643525029467606688319249314946276207 : Int) * 1000000000000000000000 * ((715 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G028082P07AtanSeries.hi) = N3.frac (134111372261714225373540210537626741929235989889452826197622522660971816301210529194813419575082072380639420518833235629080674643525029467606688319249314946276207) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G028082P07AtanShifted.lo = N3.frac (134111372261326961116322652995277201270188600506534522150815976690684279002045555770809120382850312069085267726459268157761680783695688241464890807152646274098321) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d99068af2013c033
  have hBridge21 : q11EdgeS003G028082P07AtanShifted.hi = N3.frac (134111372261714225373540210537626741929235989889452826197622522660971816301210529194813419575082072380639420518833235629080674643525029467606688319249314946276207) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_cabc4dad64de2a52
  have hInt22 : (((68187713623046875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt23 : (((68187713623046875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt24 : (134111372261326961116322652995277201270188600506534522150815976690684279002045555770809120382850312069085267726459268157761680783695688241464890807152646274098321 : Int) * ((68187713623046875 * 2 ^ 481 : Nat) : Int) = (134111372261326961116322652995277201270188600506534522150815976690684279002045555770809120382850312069085267726459268157761680783695688241464890807152646274098321 : Int) * ((68187713623046875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G028082P07AtanSeries.lo) = q11EdgeS003G028082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((68187713623046875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt27 : (((68187713623046875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt28 : (134111372261714225373540210537626741929235989889452826197622522660971816301210529194813419575082072380639420518833235629080674643525029467606688319249314946276207 : Int) * ((68187713623046875 * 2 ^ 481 : Nat) : Int) = (134111372261714225373540210537626741929235989889452826197622522660971816301210529194813419575082072380639420518833235629080674643525029467606688319249314946276207 : Int) * ((68187713623046875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G028082P07AtanSeries.hi) = q11EdgeS003G028082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G028082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_dbe65cdc4028f0cb : q11EdgeS003G028082P07AtanPositive.lo = N3.frac (534623421696904450803337723523772170486948160631418878488730354858675336634535454991725910657885365165475647634911901777579937858222836070343512413810204287116433) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G028082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e8ba9a777d2e9367 : q11EdgeS003G028082P07AtanPositive.hi = N3.frac (534623421697291715062683930027642797309933921691070308135026349063526181097763211872658597294857547171199816586048225777542803269329152675828576701620498985442159) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G028082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P07AtanPositive_exact : atanP q11EdgeS003G028082P07AtanMagnitude = q11EdgeS003G028082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G028082P07AtanMagnitude q11EdgeS003G028082P07AtanReduced q11EdgeS003G028082P07AtanShifted q11EdgeS003G028082P07AtanPositive
    q11EdgeS003G028082P07AtanReduced_exact q11EdgeS003G028082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082P07AtanMagnitude = N3.frac (31039856648466780227) (10114843266250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10114843266250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10114843266249999999 rfl
  have hInt7 : (1 : Int) * 10114843266250000000 < (31039856648466780227 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20925013382216780226 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G028082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G028082P07AtanShifted.lo = N3.frac (134111372261326961116322652995277201270188600506534522150815976690684279002045555770809120382850312069085267726459268157761680783695688241464890807152646274098321) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d99068af2013c033
  have hBridge24 : q11EdgeS003G028082P07AtanShifted.hi = N3.frac (134111372261714225373540210537626741929235989889452826197622522660971816301210529194813419575082072380639420518833235629080674643525029467606688319249314946276207) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_cabc4dad64de2a52
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((68187713623046875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt32 : (((68187713623046875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt33 : ((157079632679489661923 : Int) * ((68187713623046875 * 2 ^ 481 : Nat) : Int) - (134111372261714225373540210537626741929235989889452826197622522660971816301210529194813419575082072380639420518833235629080674643525029467606688319249314946276207 : Int) * 100000000000000000000) * (((68187713623046875 * 2 ^ 481 : Nat) : Int) : Int) = (534623421696904450803337723523772170486948160631418878488730354858675336634535454991725910657885365165475647634911901777579937858222836070343512413810204287116433 : Int) * 100000000000000000000 * ((68187713623046875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G028082P07AtanShifted.hi) = N3.frac (534623421696904450803337723523772170486948160631418878488730354858675336634535454991725910657885365165475647634911901777579937858222836070343512413810204287116433) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((68187713623046875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt42 : (((68187713623046875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt43 : ((314159265358979323847 : Int) * ((68187713623046875 * 2 ^ 481 : Nat) : Int) - (134111372261326961116322652995277201270188600506534522150815976690684279002045555770809120382850312069085267726459268157761680783695688241464890807152646274098321 : Int) * 200000000000000000000) * (((68187713623046875 * 2 ^ 481 : Nat) : Int) : Int) = (534623421697291715062683930027642797309933921691070308135026349063526181097763211872658597294857547171199816586048225777542803269329152675828576701620498985442159 : Int) * 200000000000000000000 * ((68187713623046875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G028082P07AtanShifted.lo) = N3.frac (534623421697291715062683930027642797309933921691070308135026349063526181097763211872658597294857547171199816586048225777542803269329152675828576701620498985442159) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G028082P07AtanPositive.lo = N3.frac (534623421696904450803337723523772170486948160631418878488730354858675336634535454991725910657885365165475647634911901777579937858222836070343512413810204287116433) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_dbe65cdc4028f0cb
  have hBridge46 : q11EdgeS003G028082P07AtanPositive.hi = N3.frac (534623421697291715062683930027642797309933921691070308135026349063526181097763211872658597294857547171199816586048225777542803269329152675828576701620498985442159) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e8ba9a777d2e9367
  have hInt47 : (((68187713623046875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt48 : (((68187713623046875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt49 : (534623421696904450803337723523772170486948160631418878488730354858675336634535454991725910657885365165475647634911901777579937858222836070343512413810204287116433 : Int) * ((68187713623046875 * 2 ^ 481 : Nat) : Int) = (534623421696904450803337723523772170486948160631418878488730354858675336634535454991725910657885365165475647634911901777579937858222836070343512413810204287116433 : Int) * ((68187713623046875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G028082P07AtanShifted.hi) = q11EdgeS003G028082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((68187713623046875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt52 : (((68187713623046875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt53 : (534623421697291715062683930027642797309933921691070308135026349063526181097763211872658597294857547171199816586048225777542803269329152675828576701620498985442159 : Int) * ((68187713623046875 * 2 ^ 481 : Nat) : Int) = (534623421697291715062683930027642797309933921691070308135026349063526181097763211872658597294857547171199816586048225777542803269329152675828576701620498985442159 : Int) * ((68187713623046875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G028082P07AtanShifted.lo) = q11EdgeS003G028082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G028082P07AtanValue_exact : atanI q11EdgeS003G028082P07AtanArgument = q11EdgeS003G028082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G028082P07AtanArgument q11EdgeS003G028082P07AtanMagnitude q11EdgeS003G028082P07AtanPositive q11EdgeS003G028082P07AtanValue
    q11EdgeS003G028082P07AtanMagnitude_exact q11EdgeS003G028082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082P07AtanArgument = N3.frac (31039856648466780227) (10114843266250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10114843266250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10114843266249999999 rfl
  have hInt7 : (0 : Int) * 10114843266250000000 ≤ (31039856648466780227 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31039856648466780227 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G028082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G028082P07AtanPositive.lo = N3.frac (534623421696904450803337723523772170486948160631418878488730354858675336634535454991725910657885365165475647634911901777579937858222836070343512413810204287116433) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_dbe65cdc4028f0cb
  have hBridge10 : q11EdgeS003G028082P07AtanPositive.hi = N3.frac (534623421697291715062683930027642797309933921691070308135026349063526181097763211872658597294857547171199816586048225777542803269329152675828576701620498985442159) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e8ba9a777d2e9367
  have hInt11 : 0 < ((68187713623046875 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt12 : (1380745907998 : Int) * ((68187713623046875 * 2 ^ 481 : Nat) : Int) ≤ (534623421696904450803337723523772170486948160631418878488730354858675336634535454991725910657885365165475647634911901777579937858222836070343512413810204287116433 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 251913073060834344591938565545701087954163604111003559036300528131523429498055815755067094183152799148152381340869944404241215337836376304856618046482913068843008 rfl
  have hInt13 : (534623421696904450803337723523772170486948160631418878488730354858675336634535454991725910657885365165475647634911901777579937858222836070343512413810204287116433 : Int) * 1099511627776 < ((1380745907998 : Int)+1) * ((68187713623046875 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 173816719243382888195735769800924031943726042801657873776256163254154059450028523078936137569318506580621928914525131464412139804888828924711381953517086931156991 rfl
  have hBridge14 : (rdn q11EdgeS003G028082P07AtanPositive.lo) = N3.frac (1380745907998) 1099511627776 := root129_rdn_cert (1380745907998 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((68187713623046875 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt16 : ((1380745908000 : Int)-1) * ((68187713623046875 * 2 ^ 481 : Nat) : Int) < (534623421697291715062683930027642797309933921691070308135026349063526181097763211872658597294857547171199816586048225777542803269329152675828576701620498985442159 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 251984836929831646405695172853597523223812002762794643507558627797593883729454378223270883574999046548116277165580380254301460087613016221591896492864769185808383 rfl
  have hInt17 : (534623421697291715062683930027642797309933921691070308135026349063526181097763211872658597294857547171199816586048225777542803269329152675828576701620498985442159 : Int) * 1099511627776 ≤ (1380745908000 : Int) * ((68187713623046875 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 173744955374385586381979162493027596674077644149866789304998063588083605218629960610732348177472259180658033089814695614351895055112189007976103507135230814191616 rfl
  have hBridge18 : (rup q11EdgeS003G028082P07AtanPositive.hi) = N3.frac (1380745908000) 1099511627776 := root129_rup_cert (1380745908000 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G028082P07AtanValue.lo = N3.frac (690372953999) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G028082P07AtanValue.hi = N3.frac (43148309625) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1380745907998 : Int) * 549755813888 = (690372953999 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G028082P07AtanPositive.lo) = q11EdgeS003G028082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1380745908000 : Int) * 34359738368 = (43148309625 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G028082P07AtanPositive.hi) = q11EdgeS003G028082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G028082P07 : EV := ⟨⟨((-234756777121 : Rat) / 549755813888), ((-234756777119 : Rat) / 549755813888)⟩, ⟨((129807558157 : Rat) / 549755813888), ((64903779079 : Rat) / 274877906944)⟩, ⟨((690372953999 : Rat) / 549755813888), ((43148309625 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS003G028082P07AtU_exact : edge q11EdgeS003G028082P07U q11EdgeS003G028082Y = q11EdgeS003G028082P07 := by
  refine q11Edge082_exact q11EdgeS003G028082P07U q11EdgeS003G028082Y q11EdgeS003G028082P07LogArgument q11EdgeS003G028082P07AtanArgument q11EdgeS003G028082P07LogValue q11EdgeS003G028082P07AtanValue q11EdgeS003G028082P07
    q11EdgeS003G028082P07LogArgument_exact q11EdgeS003G028082P07AtanArgument_exact q11EdgeS003G028082P07LogValue_exact q11EdgeS003G028082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082P07U = N3.frac (31039856648466780227) (25780382176547380625) := rfl
  have hBridge5 : q11EdgeS003G028082Y = N3.frac (16183749226000000) (41248611482475809) := rfl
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
  have hInt17 : 0 < (25780382176547380625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25780382176547380624 rfl
  have hInt18 : (0 : Int) * 25780382176547380625 ≤ (31039856648466780227 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31039856648466780227 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G028082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (41248611482475809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41248611482475808 rfl
  have hInt22 : (0 : Int) * 41248611482475809 ≤ (16183749226000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16183749226000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G028082P07LogValue.lo = N3.frac (129807558157) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G028082P07LogValue.hi = N3.frac (64903779079) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (129807558157 : Int) * (549755813888 : Int) = (129807558157 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P07LogValue.lo) = N3.frac (129807558157) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (64903779079 : Int) * (274877906944 : Int) = (64903779079 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P07LogValue.hi) = N3.frac (64903779079) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G028082P07AtanValue.lo = N3.frac (690372953999) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G028082P07AtanValue.hi = N3.frac (43148309625) (34359738368) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((129807558157 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-419948255731 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P07LogValue.lo) - (1 : Rat)) = N3.frac (-419948255731) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (25780382176547380625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (14172914985811494141291397120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (31039856648466780227 : Int) * (-419948255731 : Int) * (14172914985811494141291397120000 : Int) = (-13035133657663907991826370230937 : Int) * 25780382176547380625 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G028082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P07LogValue.lo) - (1 : Rat))) = N3.frac (-13035133657663907991826370230937) (14172914985811494141291397120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (6109015080091161267798016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (16183749226000000 : Int) * (690372953999 : Int) * (6109015080091161267798016 : Int) = (3009919924550821620359375 : Int) * 41248611482475809 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G028082Y * q11EdgeS003G028082P07AtanValue.lo) = N3.frac (3009919924550821620359375) (6109015080091161267798016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (14172914985811494141291397120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (6109015080091161267798016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (14172914985811494141291397120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-13035133657663907991826370230937 : Int) * 6109015080091161267798016 + (3009919924550821620359375 : Int) * 14172914985811494141291397120000) * (14172914985811494141291397120000 : Int) = (-6052119432706001832592620230937 : Int) * 14172914985811494141291397120000 * 6109015080091161267798016 := rfl
  have hBridge57 : ((q11EdgeS003G028082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082P07AtanValue.lo)) = N3.frac (-6052119432706001832592620230937) (14172914985811494141291397120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((64903779079 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-209974127865 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P07LogValue.hi) - (1 : Rat)) = N3.frac (-209974127865) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (25780382176547380625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1417291498581149414129139712000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (31039856648466780227 : Int) * (-209974127865 : Int) * (1417291498581149414129139712000 : Int) = (-1303513365763286813517790345071 : Int) * 25780382176547380625 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS003G028082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P07LogValue.hi) - (1 : Rat))) = N3.frac (-1303513365763286813517790345071) (1417291498581149414129139712000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (11072589832665229797883904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (16183749226000000 : Int) * (43148309625 : Int) * (11072589832665229797883904 : Int) = (5455479863256266408203125 : Int) * 41248611482475809 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS003G028082Y * q11EdgeS003G028082P07AtanValue.hi) = N3.frac (5455479863256266408203125) (11072589832665229797883904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1417291498581149414129139712000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (11072589832665229797883904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1417291498581149414129139712000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1303513365763286813517790345071 : Int) * 11072589832665229797883904 + (5455479863256266408203125 : Int) * 1417291498581149414129139712000) * (1417291498581149414129139712000 : Int) = (-605211943266484713267790345071 : Int) * 1417291498581149414129139712000 * 11072589832665229797883904 := rfl
  have hBridge77 : ((q11EdgeS003G028082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082P07AtanValue.hi)) = N3.frac (-605211943266484713267790345071) (1417291498581149414129139712000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (14172914985811494141291397120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-469513554242 : Int) * 14172914985811494141291397120000 ≤ (-6052119432706001832592620230937 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8721847495532673226552679333888 rfl
  have hInt80 : (-6052119432706001832592620230937 : Int) * 1099511627776 < ((-469513554242 : Int)+1) * 14172914985811494141291397120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5451067490278820914738717786111 rfl
  have hBridge81 : (rdn ((q11EdgeS003G028082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082P07AtanValue.lo))) = N3.frac (-469513554242) 1099511627776 := root129_rdn_cert (-469513554242 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1417291498581149414129139712000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-469513554238 : Int)-1) * 1417291498581149414129139712000 < (-605211943266484713267790345071 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1145317363196124620808890875903 rfl
  have hInt84 : (-605211943266484713267790345071 : Int) * 1099511627776 ≤ (-469513554238 : Int) * 1417291498581149414129139712000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 271974135385024793320248836096 rfl
  have hBridge85 : (rup ((q11EdgeS003G028082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082P07AtanValue.hi))) = N3.frac (-469513554238) 1099511627776 := root129_rup_cert (-469513554238 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G028082P07.g.lo = N3.frac (-234756777121) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-469513554242 : Int) * 549755813888 = (-234756777121 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G028082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082P07AtanValue.lo))) = q11EdgeS003G028082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G028082P07.g.hi = N3.frac (-234756777119) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-469513554238 : Int) * 549755813888 = (-234756777119 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G028082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082P07AtanValue.hi))) = q11EdgeS003G028082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G028082P07.l.lo = N3.frac (129807558157) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (129807558157 : Int) * 549755813888 = (129807558157 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P07LogValue.lo) = q11EdgeS003G028082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G028082P07.l.hi = N3.frac (64903779079) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (64903779079 : Int) * 274877906944 = (64903779079 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P07LogValue.hi) = q11EdgeS003G028082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G028082P07.a.lo = N3.frac (690372953999) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (690372953999 : Int) * 549755813888 = (690372953999 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G028082P07AtanValue.lo = q11EdgeS003G028082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G028082P07.a.hi = N3.frac (43148309625) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (43148309625 : Int) * 34359738368 = (43148309625 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS003G028082P07AtanValue.hi = q11EdgeS003G028082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G028082P07_exact : edge (q11EdgeS003G028082X - pinnedEdge 7) q11EdgeS003G028082Y = q11EdgeS003G028082P07 := by
  rw [q11EdgeS003G028082P07U_exact]
  exact q11EdgeS003G028082P07AtU_exact

end Li2Lean.P0.Q11Data
end
