/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G033.Coordinates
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
def q11EdgeS001G033082P07U : Rat := ((798336754275965525963 : Rat) / 626990468729638075625)
def q11EdgeS001G033082P07LogArgument : Rat := ((643865458893567755743229322224035227077369 : Rat) / 393117047877811261545848006401753219140625)
def q11EdgeS001G033082P07AtanArgument : Rat := ((798336754275965525963 : Rat) / 80770574256250000000)
theorem q11EdgeS001G033082P07U_exact : q11EdgeS001G033082X - pinnedEdge 7 = q11EdgeS001G033082P07U := by
  have hBridge1 : q11EdgeS001G033082X = N3.frac (12029608252774466888329) (5015923749837104605000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (626990468729638075625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029608252774466888329 : Int) * 32 - (36 : Int) * 5015923749837104605000) * (626990468729638075625 : Int) = (798336754275965525963 : Int) * 5015923749837104605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G033082X - pinnedEdge 7) = N3.frac (798336754275965525963) (626990468729638075625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G033082P07U = N3.frac (798336754275965525963) (626990468729638075625) := rfl
  have hInt9 : (626990468729638075625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (626990468729638075625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (798336754275965525963 : Int) * 626990468729638075625 = (798336754275965525963 : Int) * 626990468729638075625 := rfl
  have hBridge12 : (q11EdgeS001G033082X - pinnedEdge 7) = q11EdgeS001G033082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G033082P07LogArgument_exact : q11EdgeS001G033082P07U ^ 2 + q11EdgeS001G033082Y ^ 2 = q11EdgeS001G033082P07LogArgument := by
  have hBridge1 : q11EdgeS001G033082P07U = N3.frac (798336754275965525963) (626990468729638075625) := rfl
  have hInt2 : (626990468729638075625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (626990468729638075625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (393117047877811261545848006401753219140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (798336754275965525963 : Int) * (798336754275965525963 : Int) * (393117047877811261545848006401753219140625 : Int) = (637341573227883360502565259724035227077369 : Int) * 626990468729638075625 * 626990468729638075625 := rfl
  have hBridge6 : (q11EdgeS001G033082P07U * q11EdgeS001G033082P07U) = N3.frac (637341573227883360502565259724035227077369) (393117047877811261545848006401753219140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P07U ^ 2) = (q11EdgeS001G033082P07U * q11EdgeS001G033082P07U) := pow_two q11EdgeS001G033082P07U
  have hBridge8 : (q11EdgeS001G033082P07U ^ 2) = N3.frac (637341573227883360502565259724035227077369) (393117047877811261545848006401753219140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082Y = N3.frac (129232918810000000) (1003184749967420921) := rfl
  have hInt10 : (1003184749967420921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1003184749967420921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1006379642567196829557370896388488241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (129232918810000000 : Int) * (129232918810000000 : Int) * (1006379642567196829557370896388488241 : Int) = (16701147304152051816100000000000000 : Int) * 1003184749967420921 * 1003184749967420921 := rfl
  have hBridge14 : (q11EdgeS001G033082Y * q11EdgeS001G033082Y) = N3.frac (16701147304152051816100000000000000) (1006379642567196829557370896388488241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G033082Y ^ 2) = (q11EdgeS001G033082Y * q11EdgeS001G033082Y) := pow_two q11EdgeS001G033082Y
  have hBridge16 : (q11EdgeS001G033082Y ^ 2) = N3.frac (16701147304152051816100000000000000) (1006379642567196829557370896388488241) := hBridge15.trans hBridge14
  have hInt17 : (393117047877811261545848006401753219140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1006379642567196829557370896388488241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (393117047877811261545848006401753219140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((637341573227883360502565259724035227077369 : Int) * 1006379642567196829557370896388488241 + (16701147304152051816100000000000000 : Int) * 393117047877811261545848006401753219140625) * (393117047877811261545848006401753219140625 : Int) = (643865458893567755743229322224035227077369 : Int) * 393117047877811261545848006401753219140625 * 1006379642567196829557370896388488241 := rfl
  have hBridge21 : ((q11EdgeS001G033082P07U ^ 2) + (q11EdgeS001G033082Y ^ 2)) = N3.frac (643865458893567755743229322224035227077369) (393117047877811261545848006401753219140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G033082P07LogArgument = N3.frac (643865458893567755743229322224035227077369) (393117047877811261545848006401753219140625) := rfl
  have hInt23 : (393117047877811261545848006401753219140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (393117047877811261545848006401753219140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (643865458893567755743229322224035227077369 : Int) * 393117047877811261545848006401753219140625 = (643865458893567755743229322224035227077369 : Int) * 393117047877811261545848006401753219140625 := rfl
  have hBridge26 : ((q11EdgeS001G033082P07U ^ 2) + (q11EdgeS001G033082Y ^ 2)) = q11EdgeS001G033082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G033082P07AtanArgument_exact : q11EdgeS001G033082P07U / q11EdgeS001G033082Y = q11EdgeS001G033082P07AtanArgument := by
  have hBridge1 : q11EdgeS001G033082P07U = N3.frac (798336754275965525963) (626990468729638075625) := rfl
  have hBridge2 : q11EdgeS001G033082Y = N3.frac (129232918810000000) (1003184749967420921) := rfl
  have hInt3 : (626990468729638075625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003184749967420921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (80770574256250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (129232918810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (798336754275965525963 : Int) * 1003184749967420921 * (80770574256250000000 : Int) = (798336754275965525963 : Int) * 626990468729638075625 * (129232918810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G033082P07U / q11EdgeS001G033082Y) = N3.frac (798336754275965525963) (80770574256250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G033082P07AtanArgument = N3.frac (798336754275965525963) (80770574256250000000) := rfl
  have hInt10 : (80770574256250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (80770574256250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (798336754275965525963 : Int) * 80770574256250000000 = (798336754275965525963 : Int) * 80770574256250000000 := rfl
  have hBridge13 : (q11EdgeS001G033082P07U / q11EdgeS001G033082Y) = q11EdgeS001G033082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G033082P07LogK : Int := 1
def q11EdgeS001G033082P07LogDown : Rat := ((900415744621 : Rat) / 1099511627776)
def q11EdgeS001G033082P07LogUp : Rat := ((450207872311 : Rat) / 549755813888)
def q11EdgeS001G033082P07LogY : Rat := ((-199095883155 : Rat) / 1999927372397)
theorem q11EdgeS001G033082P07LogK_exact : logRed q11EdgeS001G033082P07LogArgument = q11EdgeS001G033082P07LogK := by
  have hBridge1 : q11EdgeS001G033082P07LogArgument = N3.frac (643865458893567755743229322224035227077369) (393117047877811261545848006401753219140625) := rfl
  have hInt2 : (393117047877811261545848006401753219140625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-36416992447211693560182144596240493994771 : Int) * 643865458893567755743229322224035227077369 + (59645450839963446463709929541764328050620 : Int) * 393117047877811261545848006401753219140625 = 1 := rfl
  have hBridge4 : q11EdgeS001G033082P07LogArgument.num = (643865458893567755743229322224035227077369 : Int) ∧ q11EdgeS001G033082P07LogArgument.den = (393117047877811261545848006401753219140625 : Nat) := N3.canonical hInt2 (-36416992447211693560182144596240493994771) (59645450839963446463709929541764328050620) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 643865458893567755743229322224035227077369 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (643865458893567755743229322224035227077369 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 643865458893567755743229322224035227077369 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 393117047877811261545848006401753219140625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (393117047877811261545848006401753219140625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 393117047877811261545848006401753219140625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (393117047877811261545848006401753219140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (393117047877811261545848006401753219140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (643865458893567755743229322224035227077369 : Int) * 1 * (393117047877811261545848006401753219140625 : Int) = (643865458893567755743229322224035227077369 : Int) * 393117047877811261545848006401753219140625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G033082P07LogArgument / pow2z (0 : Int)) = N3.frac (643865458893567755743229322224035227077369) (393117047877811261545848006401753219140625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (393117047877811261545848006401753219140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393117047877811261545848006401753219140624 rfl
  have hInt41 : (4 : Int) * 393117047877811261545848006401753219140625 < (643865458893567755743229322224035227077369 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 359128185169458221046295941065092804669606 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G033082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G033082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G033082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 643865458893567755743229322224035227077369 : Int) - (Nat.log2 393117047877811261545848006401753219140625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G033082P07LogArgument (0) he hBridge42
theorem q11EdgeS001G033082P07LogDown_exact : rdn (q11EdgeS001G033082P07LogArgument / pow2z q11EdgeS001G033082P07LogK) = q11EdgeS001G033082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G033082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G033082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G033082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P07LogArgument = N3.frac (643865458893567755743229322224035227077369) (393117047877811261545848006401753219140625) := rfl
  have hInt10 : (393117047877811261545848006401753219140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (786234095755622523091696012803506438281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (643865458893567755743229322224035227077369 : Int) * 1 * (786234095755622523091696012803506438281250 : Int) = (643865458893567755743229322224035227077369 : Int) * 393117047877811261545848006401753219140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P07LogArgument / pow2z q11EdgeS001G033082P07LogK) = N3.frac (643865458893567755743229322224035227077369) (786234095755622523091696012803506438281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (786234095755622523091696012803506438281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (900415744621 : Int) * 786234095755622523091696012803506438281250 ≤ (643865458893567755743229322224035227077369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 590429276377012339156185690224482108745094 rfl
  have hInt18 : (643865458893567755743229322224035227077369 : Int) * 1099511627776 < ((900415744621 : Int)+1) * 786234095755622523091696012803506438281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195804819378610183935510322579024329536155 rfl
  have hBridge19 : (rdn (q11EdgeS001G033082P07LogArgument / pow2z q11EdgeS001G033082P07LogK)) = N3.frac (900415744621) 1099511627776 := root129_rdn_cert (900415744621 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G033082P07LogDown = N3.frac (900415744621) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (900415744621 : Int) * 1099511627776 = (900415744621 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G033082P07LogArgument / pow2z q11EdgeS001G033082P07LogK)) = q11EdgeS001G033082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G033082P07LogUp_exact : rup (q11EdgeS001G033082P07LogArgument / pow2z q11EdgeS001G033082P07LogK) = q11EdgeS001G033082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G033082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G033082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G033082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P07LogArgument = N3.frac (643865458893567755743229322224035227077369) (393117047877811261545848006401753219140625) := rfl
  have hInt10 : (393117047877811261545848006401753219140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (786234095755622523091696012803506438281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (643865458893567755743229322224035227077369 : Int) * 1 * (786234095755622523091696012803506438281250 : Int) = (643865458893567755743229322224035227077369 : Int) * 393117047877811261545848006401753219140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P07LogArgument / pow2z q11EdgeS001G033082P07LogK) = N3.frac (643865458893567755743229322224035227077369) (786234095755622523091696012803506438281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (786234095755622523091696012803506438281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((900415744622 : Int)-1) * 786234095755622523091696012803506438281250 < (643865458893567755743229322224035227077369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 590429276377012339156185690224482108745093 rfl
  have hInt18 : (643865458893567755743229322224035227077369 : Int) * 1099511627776 ≤ (900415744622 : Int) * 786234095755622523091696012803506438281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 195804819378610183935510322579024329536156 rfl
  have hBridge19 : (rup (q11EdgeS001G033082P07LogArgument / pow2z q11EdgeS001G033082P07LogK)) = N3.frac (900415744622) 1099511627776 := root129_rup_cert (900415744622 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G033082P07LogUp = N3.frac (450207872311) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (900415744622 : Int) * 549755813888 = (450207872311 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G033082P07LogArgument / pow2z q11EdgeS001G033082P07LogK)) = q11EdgeS001G033082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G033082P07LogY_exact : logCoordinate q11EdgeS001G033082P07LogDown = q11EdgeS001G033082P07LogY := by
  have hBridge1 : q11EdgeS001G033082P07LogDown = N3.frac (900415744621) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((900415744621 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-199095883155 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G033082P07LogDown - (1 : Rat)) = N3.frac (-199095883155) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((900415744621 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1999927372397 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G033082P07LogDown + (1 : Rat)) = N3.frac (1999927372397) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1999927372397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1999927372397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-199095883155 : Int) * 1099511627776 * (1999927372397 : Int) = (-199095883155 : Int) * 1099511627776 * (1999927372397 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G033082P07LogDown - (1 : Rat)) / (q11EdgeS001G033082P07LogDown + (1 : Rat))) = N3.frac (-199095883155) (1999927372397) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G033082P07LogDown = ((q11EdgeS001G033082P07LogDown - (1 : Rat)) / (q11EdgeS001G033082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G033082P07LogDown = N3.frac (-199095883155) (1999927372397) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G033082P07LogY = N3.frac (-199095883155) (1999927372397) := rfl
  have hInt23 : (1999927372397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1999927372397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-199095883155 : Int) * 1999927372397 = (-199095883155 : Int) * 1999927372397 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G033082P07LogDown = q11EdgeS001G033082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G033082P07LogH0 : Rat := ((79081311440066731677211502788632918868835672527355322839591180664473538692443182478927138707820034212812454599186116754874748 : Rat) / 78819371972271059277327309728953829614774218533289158219581150531761985610619219929176656647174028642228046365704738056062773)
def q11EdgeS001G033082P07LogH1 : Rat := ((19824289704419660573659233778521357617705008398300853781453551009402880114498971642424416177845752717 : Rat) / 59118822559618452907219034982203311633972008875680952273315075489320496677990385107201784766877333191)
def q11EdgeS001G033082P07LogH2 : Rat := ((4962074795715636955491642636966598318921351054613175798575584040334654816608 : Rat) / 24634631854951271563479180543542808905389507515887148017495936088878734988665)
def q11EdgeS001G033082P07LogH3 : Rat := ((177341877310755924719922720509717362411396461613991 : Rat) / 1231821055333744606343777385051944659270614953207837)
def q11EdgeS001G033082P07LogH4 : Rat := ((44353556979693880607567924 : Rat) / 395971239991414103035035291)
def q11EdgeS001G033082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G033082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G033082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G033082P07LogP1 : Rat := ((39639170689269412754025 : Rat) / 3999709494862768717525609)
def q11EdgeS001G033082P07LogP2 : Rat := ((1571263852933035331006253676778481335153700625 : Rat) / 15997676043295384497971134870804476094423570820881)
def q11EdgeS001G033082P07LogP3 : Rat := ((62283596064291699294543125242685079563916827970741798157051613765625 : Rat) / 63986056766107198866179689723487815338674045495810774071418015815269441529)
def q11EdgeS001G033082P07LogP4 : Rat := ((2468870095533967281368517305434188430533407113102774713733794247002183360504292632125390625 : Rat) / 255925638786227068862420064858022994086458912881735724126905088698357128476148853277929804185616161)
def q11EdgeS001G033082P07LogP5 : Rat := ((97863963126503810755275717959163876772290640676468412887314525863021925281502836081364934726030808302410166015625 : Rat) / 1023628207432091678926328697778621163828236604328430626228326630282623189748301557521774761651610761587377225528632961767049)
def q11EdgeS001G033082P07LogP6 : Rat := ((3879246338699852454163040632565555889573378583819216393469566857640323337982039120665859992164007327817479219703935573887051992431640625 : Rat) / 4094215460475492844229260420003626602564657763666603264633275786253417884147961898624638605760113027534206727961328239072542964983752161007549857841)
theorem q11EdgeS001G033082P07LogH6_exact : hsum (q11EdgeS001G033082P07LogY ^ 2) 6 0 = q11EdgeS001G033082P07LogH6 := by
  have hBridge1 : q11EdgeS001G033082P07LogY = N3.frac (-199095883155) (1999927372397) := rfl
  have hInt2 : (1999927372397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999927372397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3999709494862768717525609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199095883155 : Int) * (-199095883155 : Int) * (3999709494862768717525609 : Int) = (39639170689269412754025 : Int) * 1999927372397 * 1999927372397 := rfl
  have hBridge6 : (q11EdgeS001G033082P07LogY * q11EdgeS001G033082P07LogY) = N3.frac (39639170689269412754025) (3999709494862768717525609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P07LogY ^ 2) = (q11EdgeS001G033082P07LogY * q11EdgeS001G033082P07LogY) := pow_two q11EdgeS001G033082P07LogY
  have hBridge8 : (q11EdgeS001G033082P07LogY ^ 2) = N3.frac (39639170689269412754025) (3999709494862768717525609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G033082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G033082P07LogH5_exact : hsum (q11EdgeS001G033082P07LogY ^ 2) 5 1 = q11EdgeS001G033082P07LogH5 := by
  have hBridge1 : q11EdgeS001G033082P07LogY = N3.frac (-199095883155) (1999927372397) := rfl
  have hInt2 : (1999927372397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999927372397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3999709494862768717525609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199095883155 : Int) * (-199095883155 : Int) * (3999709494862768717525609 : Int) = (39639170689269412754025 : Int) * 1999927372397 * 1999927372397 := rfl
  have hBridge6 : (q11EdgeS001G033082P07LogY * q11EdgeS001G033082P07LogY) = N3.frac (39639170689269412754025) (3999709494862768717525609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P07LogY ^ 2) = (q11EdgeS001G033082P07LogY * q11EdgeS001G033082P07LogY) := pow_two q11EdgeS001G033082P07LogY
  have hBridge8 : (q11EdgeS001G033082P07LogY ^ 2) = N3.frac (39639170689269412754025) (3999709494862768717525609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3999709494862768717525609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39639170689269412754025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3999709494862768717525609 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G033082P07LogY ^ 2) * q11EdgeS001G033082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G033082P07LogY ^ 2) * q11EdgeS001G033082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G033082P07LogY ^ 2) * q11EdgeS001G033082P07LogH6)) = q11EdgeS001G033082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082P07LogY ^ 2) 5 0 q11EdgeS001G033082P07LogH6 q11EdgeS001G033082P07LogH5 q11EdgeS001G033082P07LogH6_exact hBridge32
theorem q11EdgeS001G033082P07LogH4_exact : hsum (q11EdgeS001G033082P07LogY ^ 2) 4 2 = q11EdgeS001G033082P07LogH4 := by
  have hBridge1 : q11EdgeS001G033082P07LogY = N3.frac (-199095883155) (1999927372397) := rfl
  have hInt2 : (1999927372397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999927372397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3999709494862768717525609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199095883155 : Int) * (-199095883155 : Int) * (3999709494862768717525609 : Int) = (39639170689269412754025 : Int) * 1999927372397 * 1999927372397 := rfl
  have hBridge6 : (q11EdgeS001G033082P07LogY * q11EdgeS001G033082P07LogY) = N3.frac (39639170689269412754025) (3999709494862768717525609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P07LogY ^ 2) = (q11EdgeS001G033082P07LogY * q11EdgeS001G033082P07LogY) := pow_two q11EdgeS001G033082P07LogY
  have hBridge8 : (q11EdgeS001G033082P07LogY ^ 2) = N3.frac (39639170689269412754025) (3999709494862768717525609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P07LogH4 = N3.frac (44353556979693880607567924) (395971239991414103035035291) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3999709494862768717525609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43996804443490455892781699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39639170689269412754025 : Int) * (1 : Int) * (43996804443490455892781699 : Int) = (39639170689269412754025 : Int) * 3999709494862768717525609 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G033082P07LogY ^ 2) * q11EdgeS001G033082P07LogH5) = N3.frac (39639170689269412754025) (43996804443490455892781699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43996804443490455892781699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (395971239991414103035035291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43996804443490455892781699 + (39639170689269412754025 : Int) * 9) * (395971239991414103035035291 : Int) = (44353556979693880607567924 : Int) * 9 * 43996804443490455892781699 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G033082P07LogY ^ 2) * q11EdgeS001G033082P07LogH5)) = N3.frac (44353556979693880607567924) (395971239991414103035035291) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (395971239991414103035035291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (395971239991414103035035291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44353556979693880607567924 : Int) * 395971239991414103035035291 = (44353556979693880607567924 : Int) * 395971239991414103035035291 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G033082P07LogY ^ 2) * q11EdgeS001G033082P07LogH5)) = q11EdgeS001G033082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082P07LogY ^ 2) 4 1 q11EdgeS001G033082P07LogH5 q11EdgeS001G033082P07LogH4 q11EdgeS001G033082P07LogH5_exact hBridge32
theorem q11EdgeS001G033082P07LogH3_exact : hsum (q11EdgeS001G033082P07LogY ^ 2) 3 3 = q11EdgeS001G033082P07LogH3 := by
  have hBridge1 : q11EdgeS001G033082P07LogY = N3.frac (-199095883155) (1999927372397) := rfl
  have hInt2 : (1999927372397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999927372397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3999709494862768717525609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199095883155 : Int) * (-199095883155 : Int) * (3999709494862768717525609 : Int) = (39639170689269412754025 : Int) * 1999927372397 * 1999927372397 := rfl
  have hBridge6 : (q11EdgeS001G033082P07LogY * q11EdgeS001G033082P07LogY) = N3.frac (39639170689269412754025) (3999709494862768717525609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P07LogY ^ 2) = (q11EdgeS001G033082P07LogY * q11EdgeS001G033082P07LogY) := pow_two q11EdgeS001G033082P07LogY
  have hBridge8 : (q11EdgeS001G033082P07LogY ^ 2) = N3.frac (39639170689269412754025) (3999709494862768717525609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P07LogH3 = N3.frac (177341877310755924719922720509717362411396461613991) (1231821055333744606343777385051944659270614953207837) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082P07LogH4 = N3.frac (44353556979693880607567924) (395971239991414103035035291) := rfl
  have hInt19 : (3999709494862768717525609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (395971239991414103035035291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (175974436476249229477682483578849237038659279029691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39639170689269412754025 : Int) * (44353556979693880607567924 : Int) * (175974436476249229477682483578849237038659279029691 : Int) = (195348690643813606034319561552589338962454654900 : Int) * 3999709494862768717525609 * 395971239991414103035035291 := rfl
  have hBridge23 : ((q11EdgeS001G033082P07LogY ^ 2) * q11EdgeS001G033082P07LogH4) = N3.frac (195348690643813606034319561552589338962454654900) (175974436476249229477682483578849237038659279029691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (175974436476249229477682483578849237038659279029691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1231821055333744606343777385051944659270614953207837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 175974436476249229477682483578849237038659279029691 + (195348690643813606034319561552589338962454654900 : Int) * 7) * (1231821055333744606343777385051944659270614953207837 : Int) = (177341877310755924719922720509717362411396461613991 : Int) * 7 * 175974436476249229477682483578849237038659279029691 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G033082P07LogY ^ 2) * q11EdgeS001G033082P07LogH4)) = N3.frac (177341877310755924719922720509717362411396461613991) (1231821055333744606343777385051944659270614953207837) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1231821055333744606343777385051944659270614953207837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1231821055333744606343777385051944659270614953207837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (177341877310755924719922720509717362411396461613991 : Int) * 1231821055333744606343777385051944659270614953207837 = (177341877310755924719922720509717362411396461613991 : Int) * 1231821055333744606343777385051944659270614953207837 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G033082P07LogY ^ 2) * q11EdgeS001G033082P07LogH4)) = q11EdgeS001G033082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082P07LogY ^ 2) 3 2 q11EdgeS001G033082P07LogH4 q11EdgeS001G033082P07LogH3 q11EdgeS001G033082P07LogH4_exact hBridge32
theorem q11EdgeS001G033082P07LogH2_exact : hsum (q11EdgeS001G033082P07LogY ^ 2) 2 4 = q11EdgeS001G033082P07LogH2 := by
  have hBridge1 : q11EdgeS001G033082P07LogY = N3.frac (-199095883155) (1999927372397) := rfl
  have hInt2 : (1999927372397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999927372397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3999709494862768717525609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199095883155 : Int) * (-199095883155 : Int) * (3999709494862768717525609 : Int) = (39639170689269412754025 : Int) * 1999927372397 * 1999927372397 := rfl
  have hBridge6 : (q11EdgeS001G033082P07LogY * q11EdgeS001G033082P07LogY) = N3.frac (39639170689269412754025) (3999709494862768717525609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P07LogY ^ 2) = (q11EdgeS001G033082P07LogY * q11EdgeS001G033082P07LogY) := pow_two q11EdgeS001G033082P07LogY
  have hBridge8 : (q11EdgeS001G033082P07LogY ^ 2) = N3.frac (39639170689269412754025) (3999709494862768717525609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P07LogH2 = N3.frac (4962074795715636955491642636966598318921351054613175798575584040334654816608) (24634631854951271563479180543542808905389507515887148017495936088878734988665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082P07LogH3 = N3.frac (177341877310755924719922720509717362411396461613991) (1231821055333744606343777385051944659270614953207837) := rfl
  have hInt19 : (3999709494862768717525609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1231821055333744606343777385051944659270614953207837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4926926370990254312695836108708561781077901503177429603499187217775746997733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39639170689269412754025 : Int) * (177341877310755924719922720509717362411396461613991 : Int) * (4926926370990254312695836108708561781077901503177429603499187217775746997733 : Int) = (7029684945076528559161305651607307568689910287149239015279364511781563775 : Int) * 3999709494862768717525609 * 1231821055333744606343777385051944659270614953207837 := rfl
  have hBridge23 : ((q11EdgeS001G033082P07LogY ^ 2) * q11EdgeS001G033082P07LogH3) = N3.frac (7029684945076528559161305651607307568689910287149239015279364511781563775) (4926926370990254312695836108708561781077901503177429603499187217775746997733) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4926926370990254312695836108708561781077901503177429603499187217775746997733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24634631854951271563479180543542808905389507515887148017495936088878734988665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4926926370990254312695836108708561781077901503177429603499187217775746997733 + (7029684945076528559161305651607307568689910287149239015279364511781563775 : Int) * 5) * (24634631854951271563479180543542808905389507515887148017495936088878734988665 : Int) = (4962074795715636955491642636966598318921351054613175798575584040334654816608 : Int) * 5 * 4926926370990254312695836108708561781077901503177429603499187217775746997733 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G033082P07LogY ^ 2) * q11EdgeS001G033082P07LogH3)) = N3.frac (4962074795715636955491642636966598318921351054613175798575584040334654816608) (24634631854951271563479180543542808905389507515887148017495936088878734988665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24634631854951271563479180543542808905389507515887148017495936088878734988665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24634631854951271563479180543542808905389507515887148017495936088878734988665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4962074795715636955491642636966598318921351054613175798575584040334654816608 : Int) * 24634631854951271563479180543542808905389507515887148017495936088878734988665 = (4962074795715636955491642636966598318921351054613175798575584040334654816608 : Int) * 24634631854951271563479180543542808905389507515887148017495936088878734988665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G033082P07LogY ^ 2) * q11EdgeS001G033082P07LogH3)) = q11EdgeS001G033082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082P07LogY ^ 2) 2 3 q11EdgeS001G033082P07LogH3 q11EdgeS001G033082P07LogH2 q11EdgeS001G033082P07LogH3_exact hBridge32
theorem q11EdgeS001G033082P07LogH1_exact : hsum (q11EdgeS001G033082P07LogY ^ 2) 1 5 = q11EdgeS001G033082P07LogH1 := by
  have hBridge1 : q11EdgeS001G033082P07LogY = N3.frac (-199095883155) (1999927372397) := rfl
  have hInt2 : (1999927372397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999927372397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3999709494862768717525609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199095883155 : Int) * (-199095883155 : Int) * (3999709494862768717525609 : Int) = (39639170689269412754025 : Int) * 1999927372397 * 1999927372397 := rfl
  have hBridge6 : (q11EdgeS001G033082P07LogY * q11EdgeS001G033082P07LogY) = N3.frac (39639170689269412754025) (3999709494862768717525609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P07LogY ^ 2) = (q11EdgeS001G033082P07LogY * q11EdgeS001G033082P07LogY) := pow_two q11EdgeS001G033082P07LogY
  have hBridge8 : (q11EdgeS001G033082P07LogY ^ 2) = N3.frac (39639170689269412754025) (3999709494862768717525609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P07LogH1 = N3.frac (19824289704419660573659233778521357617705008398300853781453551009402880114498971642424416177845752717) (59118822559618452907219034982203311633972008875680952273315075489320496677990385107201784766877333191) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082P07LogH2 = N3.frac (4962074795715636955491642636966598318921351054613175798575584040334654816608) (24634631854951271563479180543542808905389507515887148017495936088878734988665) := rfl
  have hInt19 : (3999709494862768717525609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24634631854951271563479180543542808905389507515887148017495936088878734988665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19706274186539484302406344994067770544657336291893650757771691829773498892663461702400594922292444397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39639170689269412754025 : Int) * (4962074795715636955491642636966598318921351054613175798575584040334654816608 : Int) * (19706274186539484302406344994067770544657336291893650757771691829773498892663461702400594922292444397 : Int) = (39338505960058757084296261484529024349224035469067674560619726543127073945169980007940418517769440 : Int) * 3999709494862768717525609 * 24634631854951271563479180543542808905389507515887148017495936088878734988665 := rfl
  have hBridge23 : ((q11EdgeS001G033082P07LogY ^ 2) * q11EdgeS001G033082P07LogH2) = N3.frac (39338505960058757084296261484529024349224035469067674560619726543127073945169980007940418517769440) (19706274186539484302406344994067770544657336291893650757771691829773498892663461702400594922292444397) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19706274186539484302406344994067770544657336291893650757771691829773498892663461702400594922292444397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (59118822559618452907219034982203311633972008875680952273315075489320496677990385107201784766877333191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19706274186539484302406344994067770544657336291893650757771691829773498892663461702400594922292444397 + (39338505960058757084296261484529024349224035469067674560619726543127073945169980007940418517769440 : Int) * 3) * (59118822559618452907219034982203311633972008875680952273315075489320496677990385107201784766877333191 : Int) = (19824289704419660573659233778521357617705008398300853781453551009402880114498971642424416177845752717 : Int) * 3 * 19706274186539484302406344994067770544657336291893650757771691829773498892663461702400594922292444397 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G033082P07LogY ^ 2) * q11EdgeS001G033082P07LogH2)) = N3.frac (19824289704419660573659233778521357617705008398300853781453551009402880114498971642424416177845752717) (59118822559618452907219034982203311633972008875680952273315075489320496677990385107201784766877333191) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (59118822559618452907219034982203311633972008875680952273315075489320496677990385107201784766877333191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59118822559618452907219034982203311633972008875680952273315075489320496677990385107201784766877333191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19824289704419660573659233778521357617705008398300853781453551009402880114498971642424416177845752717 : Int) * 59118822559618452907219034982203311633972008875680952273315075489320496677990385107201784766877333191 = (19824289704419660573659233778521357617705008398300853781453551009402880114498971642424416177845752717 : Int) * 59118822559618452907219034982203311633972008875680952273315075489320496677990385107201784766877333191 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G033082P07LogY ^ 2) * q11EdgeS001G033082P07LogH2)) = q11EdgeS001G033082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082P07LogY ^ 2) 1 4 q11EdgeS001G033082P07LogH2 q11EdgeS001G033082P07LogH1 q11EdgeS001G033082P07LogH2_exact hBridge32
theorem q11EdgeS001G033082P07LogH0_exact : hsum (q11EdgeS001G033082P07LogY ^ 2) 0 6 = q11EdgeS001G033082P07LogH0 := by
  have hBridge1 : q11EdgeS001G033082P07LogY = N3.frac (-199095883155) (1999927372397) := rfl
  have hInt2 : (1999927372397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999927372397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3999709494862768717525609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199095883155 : Int) * (-199095883155 : Int) * (3999709494862768717525609 : Int) = (39639170689269412754025 : Int) * 1999927372397 * 1999927372397 := rfl
  have hBridge6 : (q11EdgeS001G033082P07LogY * q11EdgeS001G033082P07LogY) = N3.frac (39639170689269412754025) (3999709494862768717525609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P07LogY ^ 2) = (q11EdgeS001G033082P07LogY * q11EdgeS001G033082P07LogY) := pow_two q11EdgeS001G033082P07LogY
  have hBridge8 : (q11EdgeS001G033082P07LogY ^ 2) = N3.frac (39639170689269412754025) (3999709494862768717525609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P07LogH0 = N3.frac (79081311440066731677211502788632918868835672527355322839591180664473538692443182478927138707820034212812454599186116754874748) (78819371972271059277327309728953829614774218533289158219581150531761985610619219929176656647174028642228046365704738056062773) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082P07LogH1 = N3.frac (19824289704419660573659233778521357617705008398300853781453551009402880114498971642424416177845752717) (59118822559618452907219034982203311633972008875680952273315075489320496677990385107201784766877333191) := rfl
  have hInt19 : (3999709494862768717525609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (59118822559618452907219034982203311633972008875680952273315075489320496677990385107201784766877333191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (78819371972271059277327309728953829614774218533289158219581150531761985610619219929176656647174028642228046365704738056062773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39639170689269412754025 : Int) * (19824289704419660573659233778521357617705008398300853781453551009402880114498971642424416177845752717 : Int) * (78819371972271059277327309728953829614774218533289158219581150531761985610619219929176656647174028642228046365704738056062773 : Int) = (261939467795672399884193059679089254061453994066164620010030132711553081823962549750482060646005570584408233481378698811975 : Int) * 3999709494862768717525609 * 59118822559618452907219034982203311633972008875680952273315075489320496677990385107201784766877333191 := rfl
  have hBridge23 : ((q11EdgeS001G033082P07LogY ^ 2) * q11EdgeS001G033082P07LogH1) = N3.frac (261939467795672399884193059679089254061453994066164620010030132711553081823962549750482060646005570584408233481378698811975) (78819371972271059277327309728953829614774218533289158219581150531761985610619219929176656647174028642228046365704738056062773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (78819371972271059277327309728953829614774218533289158219581150531761985610619219929176656647174028642228046365704738056062773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (78819371972271059277327309728953829614774218533289158219581150531761985610619219929176656647174028642228046365704738056062773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 78819371972271059277327309728953829614774218533289158219581150531761985610619219929176656647174028642228046365704738056062773 + (261939467795672399884193059679089254061453994066164620010030132711553081823962549750482060646005570584408233481378698811975 : Int) * 1) * (78819371972271059277327309728953829614774218533289158219581150531761985610619219929176656647174028642228046365704738056062773 : Int) = (79081311440066731677211502788632918868835672527355322839591180664473538692443182478927138707820034212812454599186116754874748 : Int) * 1 * 78819371972271059277327309728953829614774218533289158219581150531761985610619219929176656647174028642228046365704738056062773 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G033082P07LogY ^ 2) * q11EdgeS001G033082P07LogH1)) = N3.frac (79081311440066731677211502788632918868835672527355322839591180664473538692443182478927138707820034212812454599186116754874748) (78819371972271059277327309728953829614774218533289158219581150531761985610619219929176656647174028642228046365704738056062773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (78819371972271059277327309728953829614774218533289158219581150531761985610619219929176656647174028642228046365704738056062773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (78819371972271059277327309728953829614774218533289158219581150531761985610619219929176656647174028642228046365704738056062773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (79081311440066731677211502788632918868835672527355322839591180664473538692443182478927138707820034212812454599186116754874748 : Int) * 78819371972271059277327309728953829614774218533289158219581150531761985610619219929176656647174028642228046365704738056062773 = (79081311440066731677211502788632918868835672527355322839591180664473538692443182478927138707820034212812454599186116754874748 : Int) * 78819371972271059277327309728953829614774218533289158219581150531761985610619219929176656647174028642228046365704738056062773 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G033082P07LogY ^ 2) * q11EdgeS001G033082P07LogH1)) = q11EdgeS001G033082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082P07LogY ^ 2) 0 5 q11EdgeS001G033082P07LogH1 q11EdgeS001G033082P07LogH0 q11EdgeS001G033082P07LogH1_exact hBridge32
theorem q11EdgeS001G033082P07LogP0_exact : (q11EdgeS001G033082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G033082P07LogP0 := by
  have hBridge1 : q11EdgeS001G033082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G033082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G033082P07LogP1_exact : (q11EdgeS001G033082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G033082P07LogP1 := by
  have hBridge1 : q11EdgeS001G033082P07LogP1 = N3.frac (39639170689269412754025) (3999709494862768717525609) := rfl
  have hBridge2 : q11EdgeS001G033082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G033082P07LogY = N3.frac (-199095883155) (1999927372397) := rfl
  have hInt4 : (1999927372397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1999927372397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3999709494862768717525609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-199095883155 : Int) * (-199095883155 : Int) * (3999709494862768717525609 : Int) = (39639170689269412754025 : Int) * 1999927372397 * 1999927372397 := rfl
  have hBridge8 : (q11EdgeS001G033082P07LogY * q11EdgeS001G033082P07LogY) = N3.frac (39639170689269412754025) (3999709494862768717525609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P07LogY ^ 2) = (q11EdgeS001G033082P07LogY * q11EdgeS001G033082P07LogY) := pow_two q11EdgeS001G033082P07LogY
  have hBridge10 : (q11EdgeS001G033082P07LogY ^ 2) = N3.frac (39639170689269412754025) (3999709494862768717525609) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3999709494862768717525609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3999709494862768717525609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (39639170689269412754025 : Int) * (3999709494862768717525609 : Int) = (39639170689269412754025 : Int) * 1 * 3999709494862768717525609 := rfl
  have hBridge15 : (q11EdgeS001G033082P07LogP0 * (q11EdgeS001G033082P07LogY ^ 2)) = N3.frac (39639170689269412754025) (3999709494862768717525609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3999709494862768717525609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3999709494862768717525609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39639170689269412754025 : Int) * 3999709494862768717525609 = (39639170689269412754025 : Int) * 3999709494862768717525609 := rfl
  have hBridge19 : (q11EdgeS001G033082P07LogP0 * (q11EdgeS001G033082P07LogY ^ 2)) = q11EdgeS001G033082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P07LogY ^ 2) 0 q11EdgeS001G033082P07LogP0 q11EdgeS001G033082P07LogP1 q11EdgeS001G033082P07LogP0_exact hBridge19
theorem q11EdgeS001G033082P07LogP2_exact : (q11EdgeS001G033082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G033082P07LogP2 := by
  have hBridge1 : q11EdgeS001G033082P07LogP2 = N3.frac (1571263852933035331006253676778481335153700625) (15997676043295384497971134870804476094423570820881) := rfl
  have hBridge2 : q11EdgeS001G033082P07LogP1 = N3.frac (39639170689269412754025) (3999709494862768717525609) := rfl
  have hBridge3 : q11EdgeS001G033082P07LogY = N3.frac (-199095883155) (1999927372397) := rfl
  have hInt4 : (1999927372397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1999927372397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3999709494862768717525609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-199095883155 : Int) * (-199095883155 : Int) * (3999709494862768717525609 : Int) = (39639170689269412754025 : Int) * 1999927372397 * 1999927372397 := rfl
  have hBridge8 : (q11EdgeS001G033082P07LogY * q11EdgeS001G033082P07LogY) = N3.frac (39639170689269412754025) (3999709494862768717525609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P07LogY ^ 2) = (q11EdgeS001G033082P07LogY * q11EdgeS001G033082P07LogY) := pow_two q11EdgeS001G033082P07LogY
  have hBridge10 : (q11EdgeS001G033082P07LogY ^ 2) = N3.frac (39639170689269412754025) (3999709494862768717525609) := hBridge9.trans hBridge8
  have hInt11 : (3999709494862768717525609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3999709494862768717525609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15997676043295384497971134870804476094423570820881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39639170689269412754025 : Int) * (39639170689269412754025 : Int) * (15997676043295384497971134870804476094423570820881 : Int) = (1571263852933035331006253676778481335153700625 : Int) * 3999709494862768717525609 * 3999709494862768717525609 := rfl
  have hBridge15 : (q11EdgeS001G033082P07LogP1 * (q11EdgeS001G033082P07LogY ^ 2)) = N3.frac (1571263852933035331006253676778481335153700625) (15997676043295384497971134870804476094423570820881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15997676043295384497971134870804476094423570820881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15997676043295384497971134870804476094423570820881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1571263852933035331006253676778481335153700625 : Int) * 15997676043295384497971134870804476094423570820881 = (1571263852933035331006253676778481335153700625 : Int) * 15997676043295384497971134870804476094423570820881 := rfl
  have hBridge19 : (q11EdgeS001G033082P07LogP1 * (q11EdgeS001G033082P07LogY ^ 2)) = q11EdgeS001G033082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P07LogY ^ 2) 1 q11EdgeS001G033082P07LogP1 q11EdgeS001G033082P07LogP2 q11EdgeS001G033082P07LogP1_exact hBridge19
theorem q11EdgeS001G033082P07LogP3_exact : (q11EdgeS001G033082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G033082P07LogP3 := by
  have hBridge1 : q11EdgeS001G033082P07LogP3 = N3.frac (62283596064291699294543125242685079563916827970741798157051613765625) (63986056766107198866179689723487815338674045495810774071418015815269441529) := rfl
  have hBridge2 : q11EdgeS001G033082P07LogP2 = N3.frac (1571263852933035331006253676778481335153700625) (15997676043295384497971134870804476094423570820881) := rfl
  have hBridge3 : q11EdgeS001G033082P07LogY = N3.frac (-199095883155) (1999927372397) := rfl
  have hInt4 : (1999927372397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1999927372397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3999709494862768717525609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-199095883155 : Int) * (-199095883155 : Int) * (3999709494862768717525609 : Int) = (39639170689269412754025 : Int) * 1999927372397 * 1999927372397 := rfl
  have hBridge8 : (q11EdgeS001G033082P07LogY * q11EdgeS001G033082P07LogY) = N3.frac (39639170689269412754025) (3999709494862768717525609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P07LogY ^ 2) = (q11EdgeS001G033082P07LogY * q11EdgeS001G033082P07LogY) := pow_two q11EdgeS001G033082P07LogY
  have hBridge10 : (q11EdgeS001G033082P07LogY ^ 2) = N3.frac (39639170689269412754025) (3999709494862768717525609) := hBridge9.trans hBridge8
  have hInt11 : (15997676043295384497971134870804476094423570820881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3999709494862768717525609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (63986056766107198866179689723487815338674045495810774071418015815269441529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1571263852933035331006253676778481335153700625 : Int) * (39639170689269412754025 : Int) * (63986056766107198866179689723487815338674045495810774071418015815269441529 : Int) = (62283596064291699294543125242685079563916827970741798157051613765625 : Int) * 15997676043295384497971134870804476094423570820881 * 3999709494862768717525609 := rfl
  have hBridge15 : (q11EdgeS001G033082P07LogP2 * (q11EdgeS001G033082P07LogY ^ 2)) = N3.frac (62283596064291699294543125242685079563916827970741798157051613765625) (63986056766107198866179689723487815338674045495810774071418015815269441529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (63986056766107198866179689723487815338674045495810774071418015815269441529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (63986056766107198866179689723487815338674045495810774071418015815269441529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62283596064291699294543125242685079563916827970741798157051613765625 : Int) * 63986056766107198866179689723487815338674045495810774071418015815269441529 = (62283596064291699294543125242685079563916827970741798157051613765625 : Int) * 63986056766107198866179689723487815338674045495810774071418015815269441529 := rfl
  have hBridge19 : (q11EdgeS001G033082P07LogP2 * (q11EdgeS001G033082P07LogY ^ 2)) = q11EdgeS001G033082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P07LogY ^ 2) 2 q11EdgeS001G033082P07LogP2 q11EdgeS001G033082P07LogP3 q11EdgeS001G033082P07LogP2_exact hBridge19
theorem q11EdgeS001G033082P07LogP4_exact : (q11EdgeS001G033082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G033082P07LogP4 := by
  have hBridge1 : q11EdgeS001G033082P07LogP4 = N3.frac (2468870095533967281368517305434188430533407113102774713733794247002183360504292632125390625) (255925638786227068862420064858022994086458912881735724126905088698357128476148853277929804185616161) := rfl
  have hBridge2 : q11EdgeS001G033082P07LogP3 = N3.frac (62283596064291699294543125242685079563916827970741798157051613765625) (63986056766107198866179689723487815338674045495810774071418015815269441529) := rfl
  have hBridge3 : q11EdgeS001G033082P07LogY = N3.frac (-199095883155) (1999927372397) := rfl
  have hInt4 : (1999927372397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1999927372397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3999709494862768717525609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-199095883155 : Int) * (-199095883155 : Int) * (3999709494862768717525609 : Int) = (39639170689269412754025 : Int) * 1999927372397 * 1999927372397 := rfl
  have hBridge8 : (q11EdgeS001G033082P07LogY * q11EdgeS001G033082P07LogY) = N3.frac (39639170689269412754025) (3999709494862768717525609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P07LogY ^ 2) = (q11EdgeS001G033082P07LogY * q11EdgeS001G033082P07LogY) := pow_two q11EdgeS001G033082P07LogY
  have hBridge10 : (q11EdgeS001G033082P07LogY ^ 2) = N3.frac (39639170689269412754025) (3999709494862768717525609) := hBridge9.trans hBridge8
  have hInt11 : (63986056766107198866179689723487815338674045495810774071418015815269441529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3999709494862768717525609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (255925638786227068862420064858022994086458912881735724126905088698357128476148853277929804185616161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (62283596064291699294543125242685079563916827970741798157051613765625 : Int) * (39639170689269412754025 : Int) * (255925638786227068862420064858022994086458912881735724126905088698357128476148853277929804185616161 : Int) = (2468870095533967281368517305434188430533407113102774713733794247002183360504292632125390625 : Int) * 63986056766107198866179689723487815338674045495810774071418015815269441529 * 3999709494862768717525609 := rfl
  have hBridge15 : (q11EdgeS001G033082P07LogP3 * (q11EdgeS001G033082P07LogY ^ 2)) = N3.frac (2468870095533967281368517305434188430533407113102774713733794247002183360504292632125390625) (255925638786227068862420064858022994086458912881735724126905088698357128476148853277929804185616161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (255925638786227068862420064858022994086458912881735724126905088698357128476148853277929804185616161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (255925638786227068862420064858022994086458912881735724126905088698357128476148853277929804185616161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2468870095533967281368517305434188430533407113102774713733794247002183360504292632125390625 : Int) * 255925638786227068862420064858022994086458912881735724126905088698357128476148853277929804185616161 = (2468870095533967281368517305434188430533407113102774713733794247002183360504292632125390625 : Int) * 255925638786227068862420064858022994086458912881735724126905088698357128476148853277929804185616161 := rfl
  have hBridge19 : (q11EdgeS001G033082P07LogP3 * (q11EdgeS001G033082P07LogY ^ 2)) = q11EdgeS001G033082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P07LogY ^ 2) 3 q11EdgeS001G033082P07LogP3 q11EdgeS001G033082P07LogP4 q11EdgeS001G033082P07LogP3_exact hBridge19
theorem q11EdgeS001G033082P07LogP5_exact : (q11EdgeS001G033082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G033082P07LogP5 := by
  have hBridge1 : q11EdgeS001G033082P07LogP5 = N3.frac (97863963126503810755275717959163876772290640676468412887314525863021925281502836081364934726030808302410166015625) (1023628207432091678926328697778621163828236604328430626228326630282623189748301557521774761651610761587377225528632961767049) := rfl
  have hBridge2 : q11EdgeS001G033082P07LogP4 = N3.frac (2468870095533967281368517305434188430533407113102774713733794247002183360504292632125390625) (255925638786227068862420064858022994086458912881735724126905088698357128476148853277929804185616161) := rfl
  have hBridge3 : q11EdgeS001G033082P07LogY = N3.frac (-199095883155) (1999927372397) := rfl
  have hInt4 : (1999927372397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1999927372397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3999709494862768717525609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-199095883155 : Int) * (-199095883155 : Int) * (3999709494862768717525609 : Int) = (39639170689269412754025 : Int) * 1999927372397 * 1999927372397 := rfl
  have hBridge8 : (q11EdgeS001G033082P07LogY * q11EdgeS001G033082P07LogY) = N3.frac (39639170689269412754025) (3999709494862768717525609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P07LogY ^ 2) = (q11EdgeS001G033082P07LogY * q11EdgeS001G033082P07LogY) := pow_two q11EdgeS001G033082P07LogY
  have hBridge10 : (q11EdgeS001G033082P07LogY ^ 2) = N3.frac (39639170689269412754025) (3999709494862768717525609) := hBridge9.trans hBridge8
  have hInt11 : (255925638786227068862420064858022994086458912881735724126905088698357128476148853277929804185616161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3999709494862768717525609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1023628207432091678926328697778621163828236604328430626228326630282623189748301557521774761651610761587377225528632961767049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2468870095533967281368517305434188430533407113102774713733794247002183360504292632125390625 : Int) * (39639170689269412754025 : Int) * (1023628207432091678926328697778621163828236604328430626228326630282623189748301557521774761651610761587377225528632961767049 : Int) = (97863963126503810755275717959163876772290640676468412887314525863021925281502836081364934726030808302410166015625 : Int) * 255925638786227068862420064858022994086458912881735724126905088698357128476148853277929804185616161 * 3999709494862768717525609 := rfl
  have hBridge15 : (q11EdgeS001G033082P07LogP4 * (q11EdgeS001G033082P07LogY ^ 2)) = N3.frac (97863963126503810755275717959163876772290640676468412887314525863021925281502836081364934726030808302410166015625) (1023628207432091678926328697778621163828236604328430626228326630282623189748301557521774761651610761587377225528632961767049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1023628207432091678926328697778621163828236604328430626228326630282623189748301557521774761651610761587377225528632961767049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1023628207432091678926328697778621163828236604328430626228326630282623189748301557521774761651610761587377225528632961767049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (97863963126503810755275717959163876772290640676468412887314525863021925281502836081364934726030808302410166015625 : Int) * 1023628207432091678926328697778621163828236604328430626228326630282623189748301557521774761651610761587377225528632961767049 = (97863963126503810755275717959163876772290640676468412887314525863021925281502836081364934726030808302410166015625 : Int) * 1023628207432091678926328697778621163828236604328430626228326630282623189748301557521774761651610761587377225528632961767049 := rfl
  have hBridge19 : (q11EdgeS001G033082P07LogP4 * (q11EdgeS001G033082P07LogY ^ 2)) = q11EdgeS001G033082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P07LogY ^ 2) 4 q11EdgeS001G033082P07LogP4 q11EdgeS001G033082P07LogP5 q11EdgeS001G033082P07LogP4_exact hBridge19
theorem q11EdgeS001G033082P07LogP6_exact : (q11EdgeS001G033082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G033082P07LogP6 := by
  have hBridge1 : q11EdgeS001G033082P07LogP6 = N3.frac (3879246338699852454163040632565555889573378583819216393469566857640323337982039120665859992164007327817479219703935573887051992431640625) (4094215460475492844229260420003626602564657763666603264633275786253417884147961898624638605760113027534206727961328239072542964983752161007549857841) := rfl
  have hBridge2 : q11EdgeS001G033082P07LogP5 = N3.frac (97863963126503810755275717959163876772290640676468412887314525863021925281502836081364934726030808302410166015625) (1023628207432091678926328697778621163828236604328430626228326630282623189748301557521774761651610761587377225528632961767049) := rfl
  have hBridge3 : q11EdgeS001G033082P07LogY = N3.frac (-199095883155) (1999927372397) := rfl
  have hInt4 : (1999927372397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1999927372397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3999709494862768717525609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-199095883155 : Int) * (-199095883155 : Int) * (3999709494862768717525609 : Int) = (39639170689269412754025 : Int) * 1999927372397 * 1999927372397 := rfl
  have hBridge8 : (q11EdgeS001G033082P07LogY * q11EdgeS001G033082P07LogY) = N3.frac (39639170689269412754025) (3999709494862768717525609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P07LogY ^ 2) = (q11EdgeS001G033082P07LogY * q11EdgeS001G033082P07LogY) := pow_two q11EdgeS001G033082P07LogY
  have hBridge10 : (q11EdgeS001G033082P07LogY ^ 2) = N3.frac (39639170689269412754025) (3999709494862768717525609) := hBridge9.trans hBridge8
  have hInt11 : (1023628207432091678926328697778621163828236604328430626228326630282623189748301557521774761651610761587377225528632961767049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3999709494862768717525609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4094215460475492844229260420003626602564657763666603264633275786253417884147961898624638605760113027534206727961328239072542964983752161007549857841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (97863963126503810755275717959163876772290640676468412887314525863021925281502836081364934726030808302410166015625 : Int) * (39639170689269412754025 : Int) * (4094215460475492844229260420003626602564657763666603264633275786253417884147961898624638605760113027534206727961328239072542964983752161007549857841 : Int) = (3879246338699852454163040632565555889573378583819216393469566857640323337982039120665859992164007327817479219703935573887051992431640625 : Int) * 1023628207432091678926328697778621163828236604328430626228326630282623189748301557521774761651610761587377225528632961767049 * 3999709494862768717525609 := rfl
  have hBridge15 : (q11EdgeS001G033082P07LogP5 * (q11EdgeS001G033082P07LogY ^ 2)) = N3.frac (3879246338699852454163040632565555889573378583819216393469566857640323337982039120665859992164007327817479219703935573887051992431640625) (4094215460475492844229260420003626602564657763666603264633275786253417884147961898624638605760113027534206727961328239072542964983752161007549857841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4094215460475492844229260420003626602564657763666603264633275786253417884147961898624638605760113027534206727961328239072542964983752161007549857841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4094215460475492844229260420003626602564657763666603264633275786253417884147961898624638605760113027534206727961328239072542964983752161007549857841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3879246338699852454163040632565555889573378583819216393469566857640323337982039120665859992164007327817479219703935573887051992431640625 : Int) * 4094215460475492844229260420003626602564657763666603264633275786253417884147961898624638605760113027534206727961328239072542964983752161007549857841 = (3879246338699852454163040632565555889573378583819216393469566857640323337982039120665859992164007327817479219703935573887051992431640625 : Int) * 4094215460475492844229260420003626602564657763666603264633275786253417884147961898624638605760113027534206727961328239072542964983752161007549857841 := rfl
  have hBridge19 : (q11EdgeS001G033082P07LogP5 * (q11EdgeS001G033082P07LogY ^ 2)) = q11EdgeS001G033082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P07LogY ^ 2) 5 q11EdgeS001G033082P07LogP5 q11EdgeS001G033082P07LogP6 q11EdgeS001G033082P07LogP5_exact hBridge19
def q11EdgeS001G033082P07LogPositive : QI := ⟨((4238122461 : Rat) / 8589934592), ((542479675011 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G033082P07LogPositive_exact : logPos q11EdgeS001G033082P07LogArgument q11EdgeS001G033082P07LogK = q11EdgeS001G033082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G033082P07LogArgument q11EdgeS001G033082P07LogK q11EdgeS001G033082P07LogDown q11EdgeS001G033082P07LogUp q11EdgeS001G033082P07LogY q11EdgeS001G033082P07LogH0 q11EdgeS001G033082P07LogP6 q11EdgeS001G033082P07LogPositive
    q11EdgeS001G033082P07LogDown_exact q11EdgeS001G033082P07LogUp_exact q11EdgeS001G033082P07LogY_exact q11EdgeS001G033082P07LogH0_exact q11EdgeS001G033082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P07LogDown = N3.frac (900415744621) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G033082P07LogUp = N3.frac (450207872311) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G033082P07LogY = N3.frac (-199095883155) (1999927372397) := rfl
  have hBridge7 : q11EdgeS001G033082P07LogH0 = N3.frac (79081311440066731677211502788632918868835672527355322839591180664473538692443182478927138707820034212812454599186116754874748) (78819371972271059277327309728953829614774218533289158219581150531761985610619219929176656647174028642228046365704738056062773) := rfl
  have hBridge8 : q11EdgeS001G033082P07LogP6 = N3.frac (3879246338699852454163040632565555889573378583819216393469566857640323337982039120665859992164007327817479219703935573887051992431640625) (4094215460475492844229260420003626602564657763666603264633275786253417884147961898624638605760113027534206727961328239072542964983752161007549857841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (900415744621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 900415744620 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G033082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1999927372397 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1999927372396 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-199095883155 : Int) * 1 < (0 : Int) * 1999927372397 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199095883154 rfl
  have hBridge16 : q11EdgeS001G033082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G033082P07LogY) = N3.frac (199095883155) (1999927372397) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-199095883155) (1999927372397))
  have hInt18 : (1999927372397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (78819371972271059277327309728953829614774218533289158219581150531761985610619219929176656647174028642228046365704738056062773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (157633019482485807125153036263155606733205845601700045471894925136896867172857020093064127364012219018031954363822562115594791281179476881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-199095883155 : Int) * (79081311440066731677211502788632918868835672527355322839591180664473538692443182478927138707820034212812454599186116754874748 : Int) * (157633019482485807125153036263155606733205845601700045471894925136896867172857020093064127364012219018031954363822562115594791281179476881 : Int) = (-15744763542215690795408838535427616277296301828402178897238548513542518919100039340300820857930615216402210864808301459526730604468069940 : Int) * 1999927372397 * 78819371972271059277327309728953829614774218533289158219581150531761985610619219929176656647174028642228046365704738056062773 := rfl
  have hBridge22 : (q11EdgeS001G033082P07LogY * q11EdgeS001G033082P07LogH0) = N3.frac (-15744763542215690795408838535427616277296301828402178897238548513542518919100039340300820857930615216402210864808301459526730604468069940) (157633019482485807125153036263155606733205845601700045471894925136896867172857020093064127364012219018031954363822562115594791281179476881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (157633019482485807125153036263155606733205845601700045471894925136896867172857020093064127364012219018031954363822562115594791281179476881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (157633019482485807125153036263155606733205845601700045471894925136896867172857020093064127364012219018031954363822562115594791281179476881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-15744763542215690795408838535427616277296301828402178897238548513542518919100039340300820857930615216402210864808301459526730604468069940 : Int) * (157633019482485807125153036263155606733205845601700045471894925136896867172857020093064127364012219018031954363822562115594791281179476881 : Int) = (-31489527084431381590817677070855232554592603656804357794477097027085037838200078680601641715861230432804421729616602919053461208936139880 : Int) * 1 * 157633019482485807125153036263155606733205845601700045471894925136896867172857020093064127364012219018031954363822562115594791281179476881 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G033082P07LogY * q11EdgeS001G033082P07LogH0)) = N3.frac (-31489527084431381590817677070855232554592603656804357794477097027085037838200078680601641715861230432804421729616602919053461208936139880) (157633019482485807125153036263155606733205845601700045471894925136896867172857020093064127364012219018031954363822562115594791281179476881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1999927372397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4094215460475492844229260420003626602564657763666603264633275786253417884147961898624638605760113027534206727961328239072542964983752161007549857841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8188133567895925812173000816440485568477864222587316083380289283012442242204440799079244775021548436066214573487498173798385880228843039161699667270922017414877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (199095883155 : Int) * (3879246338699852454163040632565555889573378583819216393469566857640323337982039120665859992164007327817479219703935573887051992431640625 : Int) * (8188133567895925812173000816440485568477864222587316083380289283012442242204440799079244775021548436066214573487498173798385880228843039161699667270922017414877 : Int) = (772341975779247378829784731100789203268123465322650080717877388137218334315291634256729006797474418535712623892815330712264372652579866199951171875 : Int) * 1999927372397 * 4094215460475492844229260420003626602564657763666603264633275786253417884147961898624638605760113027534206727961328239072542964983752161007549857841 := rfl
  have hBridge32 : ((-q11EdgeS001G033082P07LogY) * q11EdgeS001G033082P07LogP6) = N3.frac (772341975779247378829784731100789203268123465322650080717877388137218334315291634256729006797474418535712623892815330712264372652579866199951171875) (8188133567895925812173000816440485568477864222587316083380289283012442242204440799079244775021548436066214573487498173798385880228843039161699667270922017414877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1999927372397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1999927372397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3999709494862768717525609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-199095883155 : Int) * (-199095883155 : Int) * (3999709494862768717525609 : Int) = (39639170689269412754025 : Int) * 1999927372397 * 1999927372397 := rfl
  have hBridge37 : (q11EdgeS001G033082P07LogY * q11EdgeS001G033082P07LogY) = N3.frac (39639170689269412754025) (3999709494862768717525609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G033082P07LogY ^ 2) = (q11EdgeS001G033082P07LogY * q11EdgeS001G033082P07LogY) := pow_two q11EdgeS001G033082P07LogY
  have hBridge39 : (q11EdgeS001G033082P07LogY ^ 2) = N3.frac (39639170689269412754025) (3999709494862768717525609) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3999709494862768717525609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3999709494862768717525609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3999709494862768717525609 - (39639170689269412754025 : Int) * 1) * (3999709494862768717525609 : Int) = (3960070324173499304771584 : Int) * 1 * 3999709494862768717525609 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G033082P07LogY ^ 2)) = N3.frac (3960070324173499304771584) (3999709494862768717525609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8188133567895925812173000816440485568477864222587316083380289283012442242204440799079244775021548436066214573487498173798385880228843039161699667270922017414877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3999709494862768717525609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8106984968343572751126793977853051876732225889540231916739766069606638572695729203333942104435629693807883502013690116445529030441310619675339979452404887191552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3960070324173499304771584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (772341975779247378829784731100789203268123465322650080717877388137218334315291634256729006797474418535712623892815330712264372652579866199951171875 : Int) * 3999709494862768717525609 * (8106984968343572751126793977853051876732225889540231916739766069606638572695729203333942104435629693807883502013690116445529030441310619675339979452404887191552 : Int) = (772341975779247378829784731100789203268123465322650080717877388137218334315291634256729006797474418535712623892815330712264372652579866199951171875 : Int) * 8188133567895925812173000816440485568477864222587316083380289283012442242204440799079244775021548436066214573487498173798385880228843039161699667270922017414877 * (3960070324173499304771584 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G033082P07LogY) * q11EdgeS001G033082P07LogP6) / ((1 : Rat) - (q11EdgeS001G033082P07LogY ^ 2))) = N3.frac (772341975779247378829784731100789203268123465322650080717877388137218334315291634256729006797474418535712623892815330712264372652579866199951171875) (8106984968343572751126793977853051876732225889540231916739766069606638572695729203333942104435629693807883502013690116445529030441310619675339979452404887191552) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8106984968343572751126793977853051876732225889540231916739766069606638572695729203333942104435629693807883502013690116445529030441310619675339979452404887191552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4053492484171786375563396988926525938366112944770115958369883034803319286347864601666971052217814846903941751006845058222764515220655309837669989726202443595776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (772341975779247378829784731100789203268123465322650080717877388137218334315291634256729006797474418535712623892815330712264372652579866199951171875 : Int) * (4053492484171786375563396988926525938366112944770115958369883034803319286347864601666971052217814846903941751006845058222764515220655309837669989726202443595776 : Int) = (772341975779247378829784731100789203268123465322650080717877388137218334315291634256729006797474418535712623892815330712264372652579866199951171875 : Int) * 1 * 8106984968343572751126793977853051876732225889540231916739766069606638572695729203333942104435629693807883502013690116445529030441310619675339979452404887191552 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G033082P07LogY) * q11EdgeS001G033082P07LogP6) / ((1 : Rat) - (q11EdgeS001G033082P07LogY ^ 2)))) = N3.frac (772341975779247378829784731100789203268123465322650080717877388137218334315291634256729006797474418535712623892815330712264372652579866199951171875) (4053492484171786375563396988926525938366112944770115958369883034803319286347864601666971052217814846903941751006845058222764515220655309837669989726202443595776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G033082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G033082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G033082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G033082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((450207872311 : Int) * 1099511627776 - (900415744621 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G033082P07LogUp - q11EdgeS001G033082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (900415744621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (900415744621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (900415744621 : Int) = (1 : Int) * 1099511627776 * (900415744621 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G033082P07LogUp - q11EdgeS001G033082P07LogDown) / q11EdgeS001G033082P07LogDown) = N3.frac (1) (900415744621) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (157633019482485807125153036263155606733205845601700045471894925136896867172857020093064127364012219018031954363822562115594791281179476881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4053492484171786375563396988926525938366112944770115958369883034803319286347864601666971052217814846903941751006845058222764515220655309837669989726202443595776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (312118921281227550918381568147342497254190696747298928794480993679855585048785574328356771020771743211603514827527069483152867671990458857500589208917588156874752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-31489527084431381590817677070855232554592603656804357794477097027085037838200078680601641715861230432804421729616602919053461208936139880 : Int) * 4053492484171786375563396988926525938366112944770115958369883034803319286347864601666971052217814846903941751006845058222764515220655309837669989726202443595776 - (772341975779247378829784731100789203268123465322650080717877388137218334315291634256729006797474418535712623892815330712264372652579866199951171875 : Int) * 157633019482485807125153036263155606733205845601700045471894925136896867172857020093064127364012219018031954363822562115594791281179476881) * (312118921281227550918381568147342497254190696747298928794480993679855585048785574328356771020771743211603514827527069483152867671990458857500589208917588156874752 : Int) = (-62350370864716654186560903583464010742105004633263415741426360794249560333939958213643975417758713826886952005128109210995401596523750334262891541228609276819335 : Int) * 157633019482485807125153036263155606733205845601700045471894925136896867172857020093064127364012219018031954363822562115594791281179476881 * 4053492484171786375563396988926525938366112944770115958369883034803319286347864601666971052217814846903941751006845058222764515220655309837669989726202443595776 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G033082P07LogY * q11EdgeS001G033082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G033082P07LogY) * q11EdgeS001G033082P07LogP6) / ((1 : Rat) - (q11EdgeS001G033082P07LogY ^ 2))))) = N3.frac (-62350370864716654186560903583464010742105004633263415741426360794249560333939958213643975417758713826886952005128109210995401596523750334262891541228609276819335) (312118921281227550918381568147342497254190696747298928794480993679855585048785574328356771020771743211603514827527069483152867671990458857500589208917588156874752) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G033082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (312118921281227550918381568147342497254190696747298928794480993679855585048785574328356771020771743211603514827527069483152867671990458857500589208917588156874752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (148829899445165420016470703195258377673240040181779350659599778022697250866310870327165971289049026113321072973025831929756578289027432850599569897135538176000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-62350370864716654186560903583464010742105004633263415741426360794249560333939958213643975417758713826886952005128109210995401596523750334262891541228609276819335 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 312118921281227550918381568147342497254190696747298928794480993679855585048785574328356771020771743211603514827527069483152867671990458857500589208917588156874752) * (148829899445165420016470703195258377673240040181779350659599778022697250866310870327165971289049026113321072973025831929756578289027432850599569897135538176000000000000000000000 : Int) = (73430051527394168673772295767985608774627869639698644618786837425879703549322262795808177903448450808674440509039051432485799050291486724387749512913715144332393225743278381517 : Int) * 312118921281227550918381568147342497254190696747298928794480993679855585048785574328356771020771743211603514827527069483152867671990458857500589208917588156874752 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G033082P07LogY * q11EdgeS001G033082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G033082P07LogY) * q11EdgeS001G033082P07LogP6) / ((1 : Rat) - (q11EdgeS001G033082P07LogY ^ 2))))) + ((q11EdgeS001G033082P07LogK : Rat) * L2.lo)) = N3.frac (73430051527394168673772295767985608774627869639698644618786837425879703549322262795808177903448450808674440509039051432485799050291486724387749512913715144332393225743278381517) (148829899445165420016470703195258377673240040181779350659599778022697250866310870327165971289049026113321072973025831929756578289027432850599569897135538176000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (157633019482485807125153036263155606733205845601700045471894925136896867172857020093064127364012219018031954363822562115594791281179476881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4053492484171786375563396988926525938366112944770115958369883034803319286347864601666971052217814846903941751006845058222764515220655309837669989726202443595776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (312118921281227550918381568147342497254190696747298928794480993679855585048785574328356771020771743211603514827527069483152867671990458857500589208917588156874752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-31489527084431381590817677070855232554592603656804357794477097027085037838200078680601641715861230432804421729616602919053461208936139880 : Int) * 4053492484171786375563396988926525938366112944770115958369883034803319286347864601666971052217814846903941751006845058222764515220655309837669989726202443595776 + (772341975779247378829784731100789203268123465322650080717877388137218334315291634256729006797474418535712623892815330712264372652579866199951171875 : Int) * 157633019482485807125153036263155606733205845601700045471894925136896867172857020093064127364012219018031954363822562115594791281179476881) * (312118921281227550918381568147342497254190696747298928794480993679855585048785574328356771020771743211603514827527069483152867671990458857500589208917588156874752 : Int) = (-62350370864597713522290899487124223893515483095960124727766672681819007216166826590159420506083177559840140944673609466915908035594061620874394241833816796350585 : Int) * 157633019482485807125153036263155606733205845601700045471894925136896867172857020093064127364012219018031954363822562115594791281179476881 * 4053492484171786375563396988926525938366112944770115958369883034803319286347864601666971052217814846903941751006845058222764515220655309837669989726202443595776 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G033082P07LogY * q11EdgeS001G033082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G033082P07LogY) * q11EdgeS001G033082P07LogP6) / ((1 : Rat) - (q11EdgeS001G033082P07LogY ^ 2))))) = N3.frac (-62350370864597713522290899487124223893515483095960124727766672681819007216166826590159420506083177559840140944673609466915908035594061620874394241833816796350585) (312118921281227550918381568147342497254190696747298928794480993679855585048785574328356771020771743211603514827527069483152867671990458857500589208917588156874752) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (312118921281227550918381568147342497254190696747298928794480993679855585048785574328356771020771743211603514827527069483152867671990458857500589208917588156874752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (900415744621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (312118921281227550918381568147342497254190696747298928794480993679855585048785574328356771020771743211603514827527069483152867671990458857500589208917588156874752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-62350370864597713522290899487124223893515483095960124727766672681819007216166826590159420506083177559840140944673609466915908035594061620874394241833816796350585 : Int) * 900415744621 + (1 : Int) * 312118921281227550918381568147342497254190696747298928794480993679855585048785574328356771020771743211603514827527069483152867671990458857500589208917588156874752) * (312118921281227550918381568147342497254190696747298928794480993679855585048785574328356771020771743211603514827527069483152867671990458857500589208917588156874752 : Int) = (-62350370864251074846606031705294235505805861141052908597669865187519614401773820322034094743429110204469024826643869190038809851999356622402401003556551857457273 : Int) * 312118921281227550918381568147342497254190696747298928794480993679855585048785574328356771020771743211603514827527069483152867671990458857500589208917588156874752 * 900415744621 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G033082P07LogY * q11EdgeS001G033082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G033082P07LogY) * q11EdgeS001G033082P07LogP6) / ((1 : Rat) - (q11EdgeS001G033082P07LogY ^ 2))))) + ((q11EdgeS001G033082P07LogUp - q11EdgeS001G033082P07LogDown) / q11EdgeS001G033082P07LogDown)) = N3.frac (-62350370864251074846606031705294235505805861141052908597669865187519614401773820322034094743429110204469024826643869190038809851999356622402401003556551857457273) (312118921281227550918381568147342497254190696747298928794480993679855585048785574328356771020771743211603514827527069483152867671990458857500589208917588156874752) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G033082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (312118921281227550918381568147342497254190696747298928794480993679855585048785574328356771020771743211603514827527069483152867671990458857500589208917588156874752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (148829899445165420016470703195258377673240040181779350659599778022697250866310870327165971289049026113321072973025831929756578289027432850599569897135538176000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-62350370864251074846606031705294235505805861141052908597669865187519614401773820322034094743429110204469024826643869190038809851999356622402401003556551857457273 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 312118921281227550918381568147342497254190696747298928794480993679855585048785574328356771020771743211603514827527069483152867671990458857500589208917588156874752) * (148829899445165420016470703195258377673240040181779350659599778022697250866310870327165971289049026113321072973025831929756578289027432850599569897135538176000000000000000000000 : Int) = (73430051527616174203303293425499705410073237958427019882482881538789614161886644817373489459014470437555076700171125676111533026346594213660650764393840513509049276048128763443 : Int) * 312118921281227550918381568147342497254190696747298928794480993679855585048785574328356771020771743211603514827527069483152867671990458857500589208917588156874752 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G033082P07LogY * q11EdgeS001G033082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G033082P07LogY) * q11EdgeS001G033082P07LogP6) / ((1 : Rat) - (q11EdgeS001G033082P07LogY ^ 2))))) + ((q11EdgeS001G033082P07LogUp - q11EdgeS001G033082P07LogDown) / q11EdgeS001G033082P07LogDown)) + ((q11EdgeS001G033082P07LogK : Rat) * L2.hi)) = N3.frac (73430051527616174203303293425499705410073237958427019882482881538789614161886644817373489459014470437555076700171125676111533026346594213660650764393840513509049276048128763443) (148829899445165420016470703195258377673240040181779350659599778022697250866310870327165971289049026113321072973025831929756578289027432850599569897135538176000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (148829899445165420016470703195258377673240040181779350659599778022697250866310870327165971289049026113321072973025831929756578289027432850599569897135538176000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (542479675008 : Int) * 148829899445165420016470703195258377673240040181779350659599778022697250866310870327165971289049026113321072973025831929756578289027432850599569897135538176000000000000000000000 ≤ (73430051527394168673772295767985608774627869639698644618786837425879703549322262795808177903448450808674440509039051432485799050291486724387749512913715144332393225743278381517 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74060886734838961713380845564817460015663985918300591390325100744278477236067657513226597017776578974695826440267405008316990416871048194443331136835351034707440752467422216192 rfl
  have hInt115 : (73430051527394168673772295767985608774627869639698644618786837425879703549322262795808177903448450808674440509039051432485799050291486724387749512913715144332393225743278381517 : Int) * 1099511627776 < ((542479675008 : Int)+1) * 148829899445165420016470703195258377673240040181779350659599778022697250866310870327165971289049026113321072973025831929756578289027432850599569897135538176000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74769012710326458303089857630440917657576054263478759269274677278418773630243212813939374271272447138625246532758426921439587872156384656156238760300187141292559247532577783807 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G033082P07LogY * q11EdgeS001G033082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G033082P07LogY) * q11EdgeS001G033082P07LogP6) / ((1 : Rat) - (q11EdgeS001G033082P07LogY ^ 2))))) + ((q11EdgeS001G033082P07LogK : Rat) * L2.lo))) = N3.frac (542479675008) 1099511627776 := root129_rdn_cert (542479675008 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (148829899445165420016470703195258377673240040181779350659599778022697250866310870327165971289049026113321072973025831929756578289027432850599569897135538176000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((542479675011 : Int)-1) * 148829899445165420016470703195258377673240040181779350659599778022697250866310870327165971289049026113321072973025831929756578289027432850599569897135538176000000000000000000000 < (73430051527616174203303293425499705410073237958427019882482881538789614161886644817373489459014470437555076700171125676111533026346594213660650764393840513509049276048128763443 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20498748994408193943006788479002483514080178140952590748603298362204929634231160815871569623394246066137288306430497283903676447912296194264365318542305453872425212058972192767 rfl
  have hInt119 : (73430051527616174203303293425499705410073237958427019882482881538789614161886644817373489459014470437555076700171125676111533026346594213660650764393840513509049276048128763443 : Int) * 1099511627776 ≤ (542479675011 : Int) * 148829899445165420016470703195258377673240040181779350659599778022697250866310870327165971289049026113321072973025831929756578289027432850599569897135538176000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 128331150450757226073463914716255894159159862040826759910996479660492321232079709511294401665654780047183784666595334645852901841115136656335204578593232722127574787941027807232 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G033082P07LogY * q11EdgeS001G033082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G033082P07LogY) * q11EdgeS001G033082P07LogP6) / ((1 : Rat) - (q11EdgeS001G033082P07LogY ^ 2))))) + ((q11EdgeS001G033082P07LogUp - q11EdgeS001G033082P07LogDown) / q11EdgeS001G033082P07LogDown)) + ((q11EdgeS001G033082P07LogK : Rat) * L2.hi))) = N3.frac (542479675011) 1099511627776 := root129_rup_cert (542479675011 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G033082P07LogPositive.lo = N3.frac (4238122461) (8589934592) := rfl
  have hBridge122 : q11EdgeS001G033082P07LogPositive.hi = N3.frac (542479675011) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (542479675008 : Int) * 8589934592 = (4238122461 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G033082P07LogY * q11EdgeS001G033082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G033082P07LogY) * q11EdgeS001G033082P07LogP6) / ((1 : Rat) - (q11EdgeS001G033082P07LogY ^ 2))))) + ((q11EdgeS001G033082P07LogK : Rat) * L2.lo))) = q11EdgeS001G033082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (542479675011 : Int) * 1099511627776 = (542479675011 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G033082P07LogY * q11EdgeS001G033082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G033082P07LogY) * q11EdgeS001G033082P07LogP6) / ((1 : Rat) - (q11EdgeS001G033082P07LogY ^ 2))))) + ((q11EdgeS001G033082P07LogUp - q11EdgeS001G033082P07LogDown) / q11EdgeS001G033082P07LogDown)) + ((q11EdgeS001G033082P07LogK : Rat) * L2.hi))) = q11EdgeS001G033082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G033082P07LogValue : QI := ⟨((4238122461 : Rat) / 8589934592), ((542479675011 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G033082P07LogValue_exact : logI q11EdgeS001G033082P07LogArgument = q11EdgeS001G033082P07LogValue := by
  refine q11LogI082_exact q11EdgeS001G033082P07LogArgument q11EdgeS001G033082P07LogK q11EdgeS001G033082P07LogPositive q11EdgeS001G033082P07LogValue q11EdgeS001G033082P07LogK_exact q11EdgeS001G033082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P07LogArgument = N3.frac (643865458893567755743229322224035227077369) (393117047877811261545848006401753219140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (393117047877811261545848006401753219140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393117047877811261545848006401753219140624 rfl
  have hInt7 : (0 : Int) * 393117047877811261545848006401753219140625 < (643865458893567755743229322224035227077369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 643865458893567755743229322224035227077368 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G033082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G033082P07LogPositive.lo = N3.frac (4238122461) (8589934592) := rfl
  have hBridge10 : q11EdgeS001G033082P07LogPositive.hi = N3.frac (542479675011) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G033082P07LogValue.lo = N3.frac (4238122461) (8589934592) := rfl
  have hBridge12 : q11EdgeS001G033082P07LogValue.hi = N3.frac (542479675011) (1099511627776) := rfl
  have hInt13 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4238122461 : Int) * 8589934592 = (4238122461 : Int) * 8589934592 := rfl
  have hBridge16 : q11EdgeS001G033082P07LogPositive.lo = q11EdgeS001G033082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (542479675011 : Int) * 1099511627776 = (542479675011 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G033082P07LogPositive.hi = q11EdgeS001G033082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G033082P07AtanMagnitude : Rat := ((798336754275965525963 : Rat) / 80770574256250000000)
def q11EdgeS001G033082P07AtanReduced : Rat := ((80770574256250000000 : Rat) / 798336754275965525963)
def q11EdgeS001G033082P07AtanRatio : Rat := ((80770574256250000000 : Rat) / 798336754275965525963)
def q11EdgeS001G033082P07AtanDown : Rat := ((111241509427 : Rat) / 1099511627776)
def q11EdgeS001G033082P07AtanUp : Rat := ((27810377357 : Rat) / 274877906944)
def q11EdgeS001G033082P07AtanIndex : Nat := 0
theorem q11EdgeS001G033082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G033082P07AtanArgument = q11EdgeS001G033082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS001G033082P07AtanArgument = N3.frac (798336754275965525963) (80770574256250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (80770574256250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80770574256249999999 rfl
  have hInt5 : (0 : Int) * 80770574256250000000 ≤ (798336754275965525963 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 798336754275965525963 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G033082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G033082P07AtanMagnitude = N3.frac (798336754275965525963) (80770574256250000000) := rfl
  have hInt8 : (80770574256250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (80770574256250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (798336754275965525963 : Int) * 80770574256250000000 = (798336754275965525963 : Int) * 80770574256250000000 := rfl
  have hBridge11 : q11EdgeS001G033082P07AtanArgument = q11EdgeS001G033082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G033082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS001G033082P07AtanMagnitude = q11EdgeS001G033082P07AtanReduced := by
  have hBridge1 : q11EdgeS001G033082P07AtanMagnitude = N3.frac (798336754275965525963) (80770574256250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (80770574256250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80770574256249999999 rfl
  have hInt5 : (1 : Int) * 80770574256250000000 < (798336754275965525963 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 717566180019715525962 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G033082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (80770574256250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (798336754275965525963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (798336754275965525963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 80770574256250000000 * (798336754275965525963 : Int) = (80770574256250000000 : Int) * 1 * (798336754275965525963 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G033082P07AtanMagnitude) = N3.frac (80770574256250000000) (798336754275965525963) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G033082P07AtanReduced = N3.frac (80770574256250000000) (798336754275965525963) := rfl
  have hInt14 : (798336754275965525963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (798336754275965525963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (80770574256250000000 : Int) * 798336754275965525963 = (80770574256250000000 : Int) * 798336754275965525963 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G033082P07AtanMagnitude) = q11EdgeS001G033082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G033082P07AtanIndex_exact : atIdx q11EdgeS001G033082P07AtanReduced = q11EdgeS001G033082P07AtanIndex := by
  have hBridge1 : q11EdgeS001G033082P07AtanReduced = N3.frac (80770574256250000000) (798336754275965525963) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (798336754275965525963 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 798336754275965525962 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (80770574256250000000 : Int) * 8 < (1 : Int) * 798336754275965525963 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 152172160225965525962 rfl
  have hBridge13 : q11EdgeS001G033082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G033082P07AtanIndex]
theorem q11EdgeS001G033082P07AtanRatio_exact : (q11EdgeS001G033082P07AtanReduced - (q11EdgeS001G033082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS001G033082P07AtanReduced * ((q11EdgeS001G033082P07AtanIndex : Rat) / 4)) = q11EdgeS001G033082P07AtanRatio := by
  have hBridge1 : q11EdgeS001G033082P07AtanReduced = N3.frac (80770574256250000000) (798336754275965525963) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G033082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G033082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G033082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G033082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (798336754275965525963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (798336754275965525963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((80770574256250000000 : Int) * 1 - (0 : Int) * 798336754275965525963) * (798336754275965525963 : Int) = (80770574256250000000 : Int) * 798336754275965525963 * 1 := rfl
  have hBridge16 : (q11EdgeS001G033082P07AtanReduced - ((q11EdgeS001G033082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (80770574256250000000) (798336754275965525963) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (798336754275965525963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (80770574256250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 798336754275965525963 * 1 := rfl
  have hBridge22 : (q11EdgeS001G033082P07AtanReduced * ((q11EdgeS001G033082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G033082P07AtanReduced * ((q11EdgeS001G033082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (798336754275965525963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (798336754275965525963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (80770574256250000000 : Int) * 1 * (798336754275965525963 : Int) = (80770574256250000000 : Int) * 798336754275965525963 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G033082P07AtanReduced - ((q11EdgeS001G033082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G033082P07AtanReduced * ((q11EdgeS001G033082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (80770574256250000000) (798336754275965525963) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G033082P07AtanRatio = N3.frac (80770574256250000000) (798336754275965525963) := rfl
  have hInt35 : (798336754275965525963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (798336754275965525963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (80770574256250000000 : Int) * 798336754275965525963 = (80770574256250000000 : Int) * 798336754275965525963 := rfl
  have hBridge38 : ((q11EdgeS001G033082P07AtanReduced - ((q11EdgeS001G033082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G033082P07AtanReduced * ((q11EdgeS001G033082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G033082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G033082P07AtanDown_exact : rdn q11EdgeS001G033082P07AtanRatio = q11EdgeS001G033082P07AtanDown := by
  have hBridge1 : q11EdgeS001G033082P07AtanRatio = N3.frac (80770574256250000000) (798336754275965525963) := rfl
  have hInt2 : 0 < (798336754275965525963 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (111241509427 : Int) * 798336754275965525963 ≤ (80770574256250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 181316425659922246799 rfl
  have hInt4 : (80770574256250000000 : Int) * 1099511627776 < ((111241509427 : Int)+1) * 798336754275965525963 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 617020328616043279163 rfl
  have hBridge5 : (rdn q11EdgeS001G033082P07AtanRatio) = N3.frac (111241509427) 1099511627776 := root129_rdn_cert (111241509427 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G033082P07AtanDown = N3.frac (111241509427) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (111241509427 : Int) * 1099511627776 = (111241509427 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G033082P07AtanRatio) = q11EdgeS001G033082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G033082P07AtanUp_exact : rup q11EdgeS001G033082P07AtanRatio = q11EdgeS001G033082P07AtanUp := by
  have hBridge1 : q11EdgeS001G033082P07AtanRatio = N3.frac (80770574256250000000) (798336754275965525963) := rfl
  have hInt2 : 0 < (798336754275965525963 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((111241509428 : Int)-1) * 798336754275965525963 < (80770574256250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 181316425659922246798 rfl
  have hInt4 : (80770574256250000000 : Int) * 1099511627776 ≤ (111241509428 : Int) * 798336754275965525963 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 617020328616043279164 rfl
  have hBridge5 : (rup q11EdgeS001G033082P07AtanRatio) = N3.frac (111241509428) 1099511627776 := root129_rup_cert (111241509428 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G033082P07AtanUp = N3.frac (27810377357) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (111241509428 : Int) * 274877906944 = (27810377357 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G033082P07AtanRatio) = q11EdgeS001G033082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G033082P07AtanH0 : Rat := ((8917152842801881087270530002059342758539250634034674289918877014950351729888092049066262793930019184222213008031044039998253 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G033082P07AtanH1 : Rat := ((2452023074904269460847069482550654630602210757624747086954162628697815505849687884407127608609397403 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G033082P07AtanH2 : Rat := ((1215543317738008419052561640463822705451921085728595078173841859330973832413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G033082P07AtanH3 : Rat := ((143546384656039360054727722532701876596541969953199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G033082P07AtanH4 : Rat := ((13186811954984544952952975 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G033082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G033082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G033082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G033082P07AtanP1 : Rat := ((12374673419597329868329 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G033082P07AtanP2 : Rat := ((153132542241688673649328095465299940477252241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G033082P07AtanP3 : Rat := ((1894965200153590144775819036089905413469743436294650597536250175289 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G033082P07AtanP4 : Rat := ((23449575493402565995473470671611526246338953561499078751051597574156268432100781539522081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G033082P07AtanP5 : Rat := ((290180838559049675132423931793934132780877850872722406362819813112616908868202207282066532828125657553318072649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G033082P07AtanP6 : Rat := ((3590893109793135958849867682348086711177424844975424483454538583941719306468999074593379176068441437134183583876081245563483226233521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G033082P07AtanH6_exact : hsum (-q11EdgeS001G033082P07AtanDown ^ 2) 6 0 = q11EdgeS001G033082P07AtanH6 := by
  have hBridge1 : q11EdgeS001G033082P07AtanDown = N3.frac (111241509427) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111241509427 : Int) * (111241509427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12374673419597329868329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G033082P07AtanDown * q11EdgeS001G033082P07AtanDown) = N3.frac (12374673419597329868329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P07AtanDown ^ 2) = (q11EdgeS001G033082P07AtanDown * q11EdgeS001G033082P07AtanDown) := pow_two q11EdgeS001G033082P07AtanDown
  have hBridge8 : (q11EdgeS001G033082P07AtanDown ^ 2) = N3.frac (12374673419597329868329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P07AtanDown ^ 2)) = N3.frac (-12374673419597329868329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12374673419597329868329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G033082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G033082P07AtanH5_exact : hsum (-q11EdgeS001G033082P07AtanDown ^ 2) 5 1 = q11EdgeS001G033082P07AtanH5 := by
  have hBridge1 : q11EdgeS001G033082P07AtanDown = N3.frac (111241509427) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111241509427 : Int) * (111241509427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12374673419597329868329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G033082P07AtanDown * q11EdgeS001G033082P07AtanDown) = N3.frac (12374673419597329868329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P07AtanDown ^ 2) = (q11EdgeS001G033082P07AtanDown * q11EdgeS001G033082P07AtanDown) := pow_two q11EdgeS001G033082P07AtanDown
  have hBridge8 : (q11EdgeS001G033082P07AtanDown ^ 2) = N3.frac (12374673419597329868329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P07AtanDown ^ 2)) = N3.frac (-12374673419597329868329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12374673419597329868329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-12374673419597329868329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G033082P07AtanDown ^ 2)) * q11EdgeS001G033082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G033082P07AtanDown ^ 2)) * q11EdgeS001G033082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G033082P07AtanDown ^ 2)) * q11EdgeS001G033082P07AtanH6)) = q11EdgeS001G033082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082P07AtanDown ^ 2) 5 0 q11EdgeS001G033082P07AtanH6 q11EdgeS001G033082P07AtanH5 q11EdgeS001G033082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e2a55e30dc4c8ff0 : q11EdgeS001G033082P07AtanH4 = N3.frac (13186811954984544952952975) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G033082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P07AtanH4_exact : hsum (-q11EdgeS001G033082P07AtanDown ^ 2) 4 2 = q11EdgeS001G033082P07AtanH4 := by
  have hBridge1 : q11EdgeS001G033082P07AtanDown = N3.frac (111241509427) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111241509427 : Int) * (111241509427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12374673419597329868329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G033082P07AtanDown * q11EdgeS001G033082P07AtanDown) = N3.frac (12374673419597329868329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P07AtanDown ^ 2) = (q11EdgeS001G033082P07AtanDown * q11EdgeS001G033082P07AtanDown) := pow_two q11EdgeS001G033082P07AtanDown
  have hBridge8 : (q11EdgeS001G033082P07AtanDown ^ 2) = N3.frac (12374673419597329868329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P07AtanDown ^ 2)) = N3.frac (-12374673419597329868329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12374673419597329868329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P07AtanH4 = N3.frac (13186811954984544952952975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e2a55e30dc4c8ff0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12374673419597329868329 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-12374673419597329868329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G033082P07AtanDown ^ 2)) * q11EdgeS001G033082P07AtanH5) = N3.frac (-12374673419597329868329) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-12374673419597329868329 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13186811954984544952952975 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G033082P07AtanDown ^ 2)) * q11EdgeS001G033082P07AtanH5)) = N3.frac (13186811954984544952952975) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13186811954984544952952975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13186811954984544952952975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G033082P07AtanDown ^ 2)) * q11EdgeS001G033082P07AtanH5)) = q11EdgeS001G033082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082P07AtanDown ^ 2) 4 1 q11EdgeS001G033082P07AtanH5 q11EdgeS001G033082P07AtanH4 q11EdgeS001G033082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_42c9def7d11bcac3 : q11EdgeS001G033082P07AtanH3 = N3.frac (143546384656039360054727722532701876596541969953199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G033082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P07AtanH3_exact : hsum (-q11EdgeS001G033082P07AtanDown ^ 2) 3 3 = q11EdgeS001G033082P07AtanH3 := by
  have hBridge1 : q11EdgeS001G033082P07AtanDown = N3.frac (111241509427) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111241509427 : Int) * (111241509427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12374673419597329868329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G033082P07AtanDown * q11EdgeS001G033082P07AtanDown) = N3.frac (12374673419597329868329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P07AtanDown ^ 2) = (q11EdgeS001G033082P07AtanDown * q11EdgeS001G033082P07AtanDown) := pow_two q11EdgeS001G033082P07AtanDown
  have hBridge8 : (q11EdgeS001G033082P07AtanDown ^ 2) = N3.frac (12374673419597329868329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P07AtanDown ^ 2)) = N3.frac (-12374673419597329868329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12374673419597329868329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P07AtanH3 = N3.frac (143546384656039360054727722532701876596541969953199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_42c9def7d11bcac3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082P07AtanH4 = N3.frac (13186811954984544952952975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e2a55e30dc4c8ff0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-12374673419597329868329 : Int) * (13186811954984544952952975 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-163182491388575549633867986601448907056478828775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082P07AtanDown ^ 2)) * q11EdgeS001G033082P07AtanH4) = N3.frac (-163182491388575549633867986601448907056478828775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-163182491388575549633867986601448907056478828775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143546384656039360054727722532701876596541969953199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G033082P07AtanDown ^ 2)) * q11EdgeS001G033082P07AtanH4)) = N3.frac (143546384656039360054727722532701876596541969953199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143546384656039360054727722532701876596541969953199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143546384656039360054727722532701876596541969953199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G033082P07AtanDown ^ 2)) * q11EdgeS001G033082P07AtanH4)) = q11EdgeS001G033082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082P07AtanDown ^ 2) 3 2 q11EdgeS001G033082P07AtanH4 q11EdgeS001G033082P07AtanH3 q11EdgeS001G033082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6ef3669e661615fc : q11EdgeS001G033082P07AtanH2 = N3.frac (1215543317738008419052561640463822705451921085728595078173841859330973832413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G033082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P07AtanH2_exact : hsum (-q11EdgeS001G033082P07AtanDown ^ 2) 2 4 = q11EdgeS001G033082P07AtanH2 := by
  have hBridge1 : q11EdgeS001G033082P07AtanDown = N3.frac (111241509427) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111241509427 : Int) * (111241509427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12374673419597329868329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G033082P07AtanDown * q11EdgeS001G033082P07AtanDown) = N3.frac (12374673419597329868329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P07AtanDown ^ 2) = (q11EdgeS001G033082P07AtanDown * q11EdgeS001G033082P07AtanDown) := pow_two q11EdgeS001G033082P07AtanDown
  have hBridge8 : (q11EdgeS001G033082P07AtanDown ^ 2) = N3.frac (12374673419597329868329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P07AtanDown ^ 2)) = N3.frac (-12374673419597329868329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12374673419597329868329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P07AtanH2 = N3.frac (1215543317738008419052561640463822705451921085728595078173841859330973832413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6ef3669e661615fc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082P07AtanH3 = N3.frac (143546384656039360054727722532701876596541969953199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_42c9def7d11bcac3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-12374673419597329868329 : Int) * (143546384656039360054727722532701876596541969953199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1776339630682384269732705510203965203305050961241771960886247632962334471 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082P07AtanDown ^ 2)) * q11EdgeS001G033082P07AtanH3) = N3.frac (-1776339630682384269732705510203965203305050961241771960886247632962334471) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1776339630682384269732705510203965203305050961241771960886247632962334471 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1215543317738008419052561640463822705451921085728595078173841859330973832413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G033082P07AtanDown ^ 2)) * q11EdgeS001G033082P07AtanH3)) = N3.frac (1215543317738008419052561640463822705451921085728595078173841859330973832413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1215543317738008419052561640463822705451921085728595078173841859330973832413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1215543317738008419052561640463822705451921085728595078173841859330973832413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G033082P07AtanDown ^ 2)) * q11EdgeS001G033082P07AtanH3)) = q11EdgeS001G033082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082P07AtanDown ^ 2) 2 3 q11EdgeS001G033082P07AtanH3 q11EdgeS001G033082P07AtanH2 q11EdgeS001G033082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ea20d3de9ff10124 : q11EdgeS001G033082P07AtanH1 = N3.frac (2452023074904269460847069482550654630602210757624747086954162628697815505849687884407127608609397403) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G033082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P07AtanH1_exact : hsum (-q11EdgeS001G033082P07AtanDown ^ 2) 1 5 = q11EdgeS001G033082P07AtanH1 := by
  have hBridge1 : q11EdgeS001G033082P07AtanDown = N3.frac (111241509427) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111241509427 : Int) * (111241509427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12374673419597329868329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G033082P07AtanDown * q11EdgeS001G033082P07AtanDown) = N3.frac (12374673419597329868329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P07AtanDown ^ 2) = (q11EdgeS001G033082P07AtanDown * q11EdgeS001G033082P07AtanDown) := pow_two q11EdgeS001G033082P07AtanDown
  have hBridge8 : (q11EdgeS001G033082P07AtanDown ^ 2) = N3.frac (12374673419597329868329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P07AtanDown ^ 2)) = N3.frac (-12374673419597329868329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12374673419597329868329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P07AtanH1 = N3.frac (2452023074904269460847069482550654630602210757624747086954162628697815505849687884407127608609397403) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ea20d3de9ff10124
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082P07AtanH2 = N3.frac (1215543317738008419052561640463822705451921085728595078173841859330973832413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6ef3669e661615fc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-12374673419597329868329 : Int) * (1215543317738008419052561640463822705451921085728595078173841859330973832413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-15041951584381684319180588075178061763912965697186862334670428336848277426951950869393601802347877 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082P07AtanDown ^ 2)) * q11EdgeS001G033082P07AtanH2) = N3.frac (-15041951584381684319180588075178061763912965697186862334670428336848277426951950869393601802347877) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-15041951584381684319180588075178061763912965697186862334670428336848277426951950869393601802347877 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2452023074904269460847069482550654630602210757624747086954162628697815505849687884407127608609397403 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G033082P07AtanDown ^ 2)) * q11EdgeS001G033082P07AtanH2)) = N3.frac (2452023074904269460847069482550654630602210757624747086954162628697815505849687884407127608609397403) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2452023074904269460847069482550654630602210757624747086954162628697815505849687884407127608609397403 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2452023074904269460847069482550654630602210757624747086954162628697815505849687884407127608609397403 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G033082P07AtanDown ^ 2)) * q11EdgeS001G033082P07AtanH2)) = q11EdgeS001G033082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082P07AtanDown ^ 2) 1 4 q11EdgeS001G033082P07AtanH2 q11EdgeS001G033082P07AtanH1 q11EdgeS001G033082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7fc284bb8b1a133e : q11EdgeS001G033082P07AtanH0 = N3.frac (8917152842801881087270530002059342758539250634034674289918877014950351729888092049066262793930019184222213008031044039998253) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G033082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P07AtanH0_exact : hsum (-q11EdgeS001G033082P07AtanDown ^ 2) 0 6 = q11EdgeS001G033082P07AtanH0 := by
  have hBridge1 : q11EdgeS001G033082P07AtanDown = N3.frac (111241509427) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111241509427 : Int) * (111241509427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12374673419597329868329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G033082P07AtanDown * q11EdgeS001G033082P07AtanDown) = N3.frac (12374673419597329868329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P07AtanDown ^ 2) = (q11EdgeS001G033082P07AtanDown * q11EdgeS001G033082P07AtanDown) := pow_two q11EdgeS001G033082P07AtanDown
  have hBridge8 : (q11EdgeS001G033082P07AtanDown ^ 2) = N3.frac (12374673419597329868329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P07AtanDown ^ 2)) = N3.frac (-12374673419597329868329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12374673419597329868329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P07AtanH0 = N3.frac (8917152842801881087270530002059342758539250634034674289918877014950351729888092049066262793930019184222213008031044039998253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7fc284bb8b1a133e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082P07AtanH1 = N3.frac (2452023074904269460847069482550654630602210757624747086954162628697815505849687884407127608609397403) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ea20d3de9ff10124
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-12374673419597329868329 : Int) * (2452023074904269460847069482550654630602210757624747086954162628697815505849687884407127608609397403 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-30342984769257175887229928931093386013179938118585182039357655462992280400262690325458355185658401703191482854526024549587 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082P07AtanDown ^ 2)) * q11EdgeS001G033082P07AtanH1) = N3.frac (-30342984769257175887229928931093386013179938118585182039357655462992280400262690325458355185658401703191482854526024549587) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-30342984769257175887229928931093386013179938118585182039357655462992280400262690325458355185658401703191482854526024549587 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8917152842801881087270530002059342758539250634034674289918877014950351729888092049066262793930019184222213008031044039998253 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G033082P07AtanDown ^ 2)) * q11EdgeS001G033082P07AtanH1)) = N3.frac (8917152842801881087270530002059342758539250634034674289918877014950351729888092049066262793930019184222213008031044039998253) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8917152842801881087270530002059342758539250634034674289918877014950351729888092049066262793930019184222213008031044039998253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8917152842801881087270530002059342758539250634034674289918877014950351729888092049066262793930019184222213008031044039998253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G033082P07AtanDown ^ 2)) * q11EdgeS001G033082P07AtanH1)) = q11EdgeS001G033082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082P07AtanDown ^ 2) 0 5 q11EdgeS001G033082P07AtanH1 q11EdgeS001G033082P07AtanH0 q11EdgeS001G033082P07AtanH1_exact hBridge33
theorem q11EdgeS001G033082P07AtanP0_exact : (q11EdgeS001G033082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G033082P07AtanP0 := by
  have hBridge1 : q11EdgeS001G033082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G033082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_85e3e3506cac63f3 : q11EdgeS001G033082P07AtanP1 = N3.frac (12374673419597329868329) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G033082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P07AtanP1_exact : (q11EdgeS001G033082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G033082P07AtanP1 := by
  have hBridge1 : q11EdgeS001G033082P07AtanP1 = N3.frac (12374673419597329868329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_85e3e3506cac63f3
  have hBridge2 : q11EdgeS001G033082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G033082P07AtanDown = N3.frac (111241509427) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (111241509427 : Int) * (111241509427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12374673419597329868329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G033082P07AtanDown * q11EdgeS001G033082P07AtanDown) = N3.frac (12374673419597329868329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P07AtanDown ^ 2) = (q11EdgeS001G033082P07AtanDown * q11EdgeS001G033082P07AtanDown) := pow_two q11EdgeS001G033082P07AtanDown
  have hBridge10 : (q11EdgeS001G033082P07AtanDown ^ 2) = N3.frac (12374673419597329868329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12374673419597329868329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12374673419597329868329 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P07AtanP0 * (q11EdgeS001G033082P07AtanDown ^ 2)) = N3.frac (12374673419597329868329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12374673419597329868329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (12374673419597329868329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082P07AtanP0 * (q11EdgeS001G033082P07AtanDown ^ 2)) = q11EdgeS001G033082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P07AtanDown ^ 2) 0 q11EdgeS001G033082P07AtanP0 q11EdgeS001G033082P07AtanP1 q11EdgeS001G033082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5f9e5cbee377d22f : q11EdgeS001G033082P07AtanP2 = N3.frac (153132542241688673649328095465299940477252241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G033082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P07AtanP2_exact : (q11EdgeS001G033082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G033082P07AtanP2 := by
  have hBridge1 : q11EdgeS001G033082P07AtanP2 = N3.frac (153132542241688673649328095465299940477252241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5f9e5cbee377d22f
  have hBridge2 : q11EdgeS001G033082P07AtanP1 = N3.frac (12374673419597329868329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_85e3e3506cac63f3
  have hBridge3 : q11EdgeS001G033082P07AtanDown = N3.frac (111241509427) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (111241509427 : Int) * (111241509427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12374673419597329868329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G033082P07AtanDown * q11EdgeS001G033082P07AtanDown) = N3.frac (12374673419597329868329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P07AtanDown ^ 2) = (q11EdgeS001G033082P07AtanDown * q11EdgeS001G033082P07AtanDown) := pow_two q11EdgeS001G033082P07AtanDown
  have hBridge10 : (q11EdgeS001G033082P07AtanDown ^ 2) = N3.frac (12374673419597329868329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12374673419597329868329 : Int) * (12374673419597329868329 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (153132542241688673649328095465299940477252241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P07AtanP1 * (q11EdgeS001G033082P07AtanDown ^ 2)) = N3.frac (153132542241688673649328095465299940477252241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (153132542241688673649328095465299940477252241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (153132542241688673649328095465299940477252241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082P07AtanP1 * (q11EdgeS001G033082P07AtanDown ^ 2)) = q11EdgeS001G033082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P07AtanDown ^ 2) 1 q11EdgeS001G033082P07AtanP1 q11EdgeS001G033082P07AtanP2 q11EdgeS001G033082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5035abd82f7f1163 : q11EdgeS001G033082P07AtanP3 = N3.frac (1894965200153590144775819036089905413469743436294650597536250175289) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G033082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P07AtanP3_exact : (q11EdgeS001G033082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G033082P07AtanP3 := by
  have hBridge1 : q11EdgeS001G033082P07AtanP3 = N3.frac (1894965200153590144775819036089905413469743436294650597536250175289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5035abd82f7f1163
  have hBridge2 : q11EdgeS001G033082P07AtanP2 = N3.frac (153132542241688673649328095465299940477252241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5f9e5cbee377d22f
  have hBridge3 : q11EdgeS001G033082P07AtanDown = N3.frac (111241509427) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (111241509427 : Int) * (111241509427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12374673419597329868329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G033082P07AtanDown * q11EdgeS001G033082P07AtanDown) = N3.frac (12374673419597329868329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P07AtanDown ^ 2) = (q11EdgeS001G033082P07AtanDown * q11EdgeS001G033082P07AtanDown) := pow_two q11EdgeS001G033082P07AtanDown
  have hBridge10 : (q11EdgeS001G033082P07AtanDown ^ 2) = N3.frac (12374673419597329868329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (153132542241688673649328095465299940477252241 : Int) * (12374673419597329868329 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1894965200153590144775819036089905413469743436294650597536250175289 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P07AtanP2 * (q11EdgeS001G033082P07AtanDown ^ 2)) = N3.frac (1894965200153590144775819036089905413469743436294650597536250175289) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1894965200153590144775819036089905413469743436294650597536250175289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1894965200153590144775819036089905413469743436294650597536250175289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082P07AtanP2 * (q11EdgeS001G033082P07AtanDown ^ 2)) = q11EdgeS001G033082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P07AtanDown ^ 2) 2 q11EdgeS001G033082P07AtanP2 q11EdgeS001G033082P07AtanP3 q11EdgeS001G033082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_43f1c70877c935a2 : q11EdgeS001G033082P07AtanP4 = N3.frac (23449575493402565995473470671611526246338953561499078751051597574156268432100781539522081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G033082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P07AtanP4_exact : (q11EdgeS001G033082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G033082P07AtanP4 := by
  have hBridge1 : q11EdgeS001G033082P07AtanP4 = N3.frac (23449575493402565995473470671611526246338953561499078751051597574156268432100781539522081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_43f1c70877c935a2
  have hBridge2 : q11EdgeS001G033082P07AtanP3 = N3.frac (1894965200153590144775819036089905413469743436294650597536250175289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5035abd82f7f1163
  have hBridge3 : q11EdgeS001G033082P07AtanDown = N3.frac (111241509427) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (111241509427 : Int) * (111241509427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12374673419597329868329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G033082P07AtanDown * q11EdgeS001G033082P07AtanDown) = N3.frac (12374673419597329868329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P07AtanDown ^ 2) = (q11EdgeS001G033082P07AtanDown * q11EdgeS001G033082P07AtanDown) := pow_two q11EdgeS001G033082P07AtanDown
  have hBridge10 : (q11EdgeS001G033082P07AtanDown ^ 2) = N3.frac (12374673419597329868329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1894965200153590144775819036089905413469743436294650597536250175289 : Int) * (12374673419597329868329 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (23449575493402565995473470671611526246338953561499078751051597574156268432100781539522081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P07AtanP3 * (q11EdgeS001G033082P07AtanDown ^ 2)) = N3.frac (23449575493402565995473470671611526246338953561499078751051597574156268432100781539522081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23449575493402565995473470671611526246338953561499078751051597574156268432100781539522081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (23449575493402565995473470671611526246338953561499078751051597574156268432100781539522081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082P07AtanP3 * (q11EdgeS001G033082P07AtanDown ^ 2)) = q11EdgeS001G033082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P07AtanDown ^ 2) 3 q11EdgeS001G033082P07AtanP3 q11EdgeS001G033082P07AtanP4 q11EdgeS001G033082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e3640dbbf988b74e : q11EdgeS001G033082P07AtanP5 = N3.frac (290180838559049675132423931793934132780877850872722406362819813112616908868202207282066532828125657553318072649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G033082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P07AtanP5_exact : (q11EdgeS001G033082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G033082P07AtanP5 := by
  have hBridge1 : q11EdgeS001G033082P07AtanP5 = N3.frac (290180838559049675132423931793934132780877850872722406362819813112616908868202207282066532828125657553318072649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e3640dbbf988b74e
  have hBridge2 : q11EdgeS001G033082P07AtanP4 = N3.frac (23449575493402565995473470671611526246338953561499078751051597574156268432100781539522081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_43f1c70877c935a2
  have hBridge3 : q11EdgeS001G033082P07AtanDown = N3.frac (111241509427) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (111241509427 : Int) * (111241509427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12374673419597329868329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G033082P07AtanDown * q11EdgeS001G033082P07AtanDown) = N3.frac (12374673419597329868329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P07AtanDown ^ 2) = (q11EdgeS001G033082P07AtanDown * q11EdgeS001G033082P07AtanDown) := pow_two q11EdgeS001G033082P07AtanDown
  have hBridge10 : (q11EdgeS001G033082P07AtanDown ^ 2) = N3.frac (12374673419597329868329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23449575493402565995473470671611526246338953561499078751051597574156268432100781539522081 : Int) * (12374673419597329868329 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (290180838559049675132423931793934132780877850872722406362819813112616908868202207282066532828125657553318072649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P07AtanP4 * (q11EdgeS001G033082P07AtanDown ^ 2)) = N3.frac (290180838559049675132423931793934132780877850872722406362819813112616908868202207282066532828125657553318072649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (290180838559049675132423931793934132780877850872722406362819813112616908868202207282066532828125657553318072649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (290180838559049675132423931793934132780877850872722406362819813112616908868202207282066532828125657553318072649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082P07AtanP4 * (q11EdgeS001G033082P07AtanDown ^ 2)) = q11EdgeS001G033082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P07AtanDown ^ 2) 4 q11EdgeS001G033082P07AtanP4 q11EdgeS001G033082P07AtanP5 q11EdgeS001G033082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5a2e280e7794f4e5 : q11EdgeS001G033082P07AtanP6 = N3.frac (3590893109793135958849867682348086711177424844975424483454538583941719306468999074593379176068441437134183583876081245563483226233521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G033082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P07AtanP6_exact : (q11EdgeS001G033082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G033082P07AtanP6 := by
  have hBridge1 : q11EdgeS001G033082P07AtanP6 = N3.frac (3590893109793135958849867682348086711177424844975424483454538583941719306468999074593379176068441437134183583876081245563483226233521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5a2e280e7794f4e5
  have hBridge2 : q11EdgeS001G033082P07AtanP5 = N3.frac (290180838559049675132423931793934132780877850872722406362819813112616908868202207282066532828125657553318072649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e3640dbbf988b74e
  have hBridge3 : q11EdgeS001G033082P07AtanDown = N3.frac (111241509427) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (111241509427 : Int) * (111241509427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12374673419597329868329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G033082P07AtanDown * q11EdgeS001G033082P07AtanDown) = N3.frac (12374673419597329868329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P07AtanDown ^ 2) = (q11EdgeS001G033082P07AtanDown * q11EdgeS001G033082P07AtanDown) := pow_two q11EdgeS001G033082P07AtanDown
  have hBridge10 : (q11EdgeS001G033082P07AtanDown ^ 2) = N3.frac (12374673419597329868329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (290180838559049675132423931793934132780877850872722406362819813112616908868202207282066532828125657553318072649 : Int) * (12374673419597329868329 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3590893109793135958849867682348086711177424844975424483454538583941719306468999074593379176068441437134183583876081245563483226233521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P07AtanP5 * (q11EdgeS001G033082P07AtanDown ^ 2)) = N3.frac (3590893109793135958849867682348086711177424844975424483454538583941719306468999074593379176068441437134183583876081245563483226233521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3590893109793135958849867682348086711177424844975424483454538583941719306468999074593379176068441437134183583876081245563483226233521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3590893109793135958849867682348086711177424844975424483454538583941719306468999074593379176068441437134183583876081245563483226233521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082P07AtanP5 * (q11EdgeS001G033082P07AtanDown ^ 2)) = q11EdgeS001G033082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P07AtanDown ^ 2) 5 q11EdgeS001G033082P07AtanP5 q11EdgeS001G033082P07AtanP6 q11EdgeS001G033082P07AtanP5_exact hBridge19
def q11EdgeS001G033082P07AtanSeries : QI := ⟨((15589640098692789021473958647671059130494105217668312115592939140709729144484252831291142748865156444328808776635732164632944080298284573538383388410152652468773 : Rat) / (45045 * 2 ^ 520)), ((15589640098836176417565132626918562169072393331303339337469164855835258444920299313099689763527568294045342145411644855542605060804561732683036356539947067543003 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G033082P07AtanShifted : QI := ⟨((15589640098692789021473958647671059130494105217668312115592939140709729144484252831291142748865156444328808776635732164632944080298284573538383388410152652468773 : Rat) / (45045 * 2 ^ 520)), ((15589640098836176417565132626918562169072393331303339337469164855835258444920299313099689763527568294045342145411644855542605060804561732683036356539947067543003 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G033082P07AtanPositive : QI := ⟨((4334925808406558301370014627311846129506301423868398645137180853917987892260427053218031428120155382169334301940223755029685974836244176560458299475145995505504330290423343057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4334925808409293198923730066264272302241643209630643453630909110102812211734675567357322790813995035029712283437223509782456241586062030436006821814078271384898355954961405999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G033082P07AtanValue : QI := ⟨((1616244561903 : Rat) / 1099511627776), ((1616244561905 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_1e9107cdf1b914ff : q11EdgeS001G033082P07AtanSeries.lo = N3.frac (15589640098692789021473958647671059130494105217668312115592939140709729144484252831291142748865156444328808776635732164632944080298284573538383388410152652468773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G033082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f3f96d6afacafc6a : q11EdgeS001G033082P07AtanSeries.hi = N3.frac (15589640098836176417565132626918562169072393331303339337469164855835258444920299313099689763527568294045342145411644855542605060804561732683036356539947067543003) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G033082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P07AtanSeries_exact : atser q11EdgeS001G033082P07AtanRatio = q11EdgeS001G033082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G033082P07AtanRatio q11EdgeS001G033082P07AtanDown q11EdgeS001G033082P07AtanUp q11EdgeS001G033082P07AtanH0 q11EdgeS001G033082P07AtanP6 q11EdgeS001G033082P07AtanSeries
    q11EdgeS001G033082P07AtanDown_exact q11EdgeS001G033082P07AtanUp_exact q11EdgeS001G033082P07AtanH0_exact q11EdgeS001G033082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P07AtanDown = N3.frac (111241509427) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G033082P07AtanUp = N3.frac (27810377357) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G033082P07AtanH0 = N3.frac (8917152842801881087270530002059342758539250634034674289918877014950351729888092049066262793930019184222213008031044039998253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7fc284bb8b1a133e
  have hBridge7 : q11EdgeS001G033082P07AtanP6 = N3.frac (3590893109793135958849867682348086711177424844975424483454538583941719306468999074593379176068441437134183583876081245563483226233521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5a2e280e7794f4e5
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (111241509427 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 111241509427 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G033082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (111241509427 : Int) * (8917152842801881087270530002059342758539250634034674289918877014950351729888092049066262793930019184222213008031044039998253 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (991957542024545304062937672923370706887468234155483947066885288523853171897311949331248419138625587459946157995687412284117826163031031 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G033082P07AtanDown * q11EdgeS001G033082P07AtanH0) = N3.frac (991957542024545304062937672923370706887468234155483947066885288523853171897311949331248419138625587459946157995687412284117826163031031) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (111241509427 : Int) * (3590893109793135958849867682348086711177424844975424483454538583941719306468999074593379176068441437134183583876081245563483226233521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (399456369724402479786290239863627329376856932161917696259534659411487999049159062639633665806403020926159711009699737078168121238012600024902467 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G033082P07AtanDown * q11EdgeS001G033082P07AtanP6) = N3.frac (399456369724402479786290239863627329376856932161917696259534659411487999049159062639633665806403020926159711009699737078168121238012600024902467) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (399456369724402479786290239863627329376856932161917696259534659411487999049159062639633665806403020926159711009699737078168121238012600024902467 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (399456369724402479786290239863627329376856932161917696259534659411487999049159062639633665806403020926159711009699737078168121238012600024902467 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G033082P07AtanDown * q11EdgeS001G033082P07AtanP6) / (13 : Rat)) = N3.frac (399456369724402479786290239863627329376856932161917696259534659411487999049159062639633665806403020926159711009699737078168121238012600024902467) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((991957542024545304062937672923370706887468234155483947066885288523853171897311949331248419138625587459946157995687412284117826163031031 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (399456369724402479786290239863627329376856932161917696259534659411487999049159062639633665806403020926159711009699737078168121238012600024902467 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15589640098692789021473958647671059130494105217668312115592939140709729144484252831291142748865156444328808776635732164632944080298284573538383388410152652468773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G033082P07AtanDown * q11EdgeS001G033082P07AtanH0) - ((q11EdgeS001G033082P07AtanDown * q11EdgeS001G033082P07AtanP6) / (13 : Rat))) = N3.frac (15589640098692789021473958647671059130494105217668312115592939140709729144484252831291142748865156444328808776635732164632944080298284573538383388410152652468773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((991957542024545304062937672923370706887468234155483947066885288523853171897311949331248419138625587459946157995687412284117826163031031 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (399456369724402479786290239863627329376856932161917696259534659411487999049159062639633665806403020926159711009699737078168121238012600024902467 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15589640098695557254116148756855978121856360155060893734132821230344807719673974443124553421169249105632847149570750451430241299476236278618562815728325226565083 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G033082P07AtanDown * q11EdgeS001G033082P07AtanH0) + ((q11EdgeS001G033082P07AtanDown * q11EdgeS001G033082P07AtanP6) / (13 : Rat))) = N3.frac (15589640098695557254116148756855978121856360155060893734132821230344807719673974443124553421169249105632847149570750451430241299476236278618562815728325226565083) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((27810377357 : Int) * 1099511627776 - (111241509427 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G033082P07AtanUp - q11EdgeS001G033082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((15589640098695557254116148756855978121856360155060893734132821230344807719673974443124553421169249105632847149570750451430241299476236278618562815728325226565083 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15589640098836176417565132626918562169072393331303339337469164855835258444920299313099689763527568294045342145411644855542605060804561732683036356539947067543003 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G033082P07AtanDown * q11EdgeS001G033082P07AtanH0) + ((q11EdgeS001G033082P07AtanDown * q11EdgeS001G033082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G033082P07AtanUp - q11EdgeS001G033082P07AtanDown)) = N3.frac (15589640098836176417565132626918562169072393331303339337469164855835258444920299313099689763527568294045342145411644855542605060804561732683036356539947067543003) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G033082P07AtanSeries.lo = N3.frac (15589640098692789021473958647671059130494105217668312115592939140709729144484252831291142748865156444328808776635732164632944080298284573538383388410152652468773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e9107cdf1b914ff
  have hBridge52 : q11EdgeS001G033082P07AtanSeries.hi = N3.frac (15589640098836176417565132626918562169072393331303339337469164855835258444920299313099689763527568294045342145411644855542605060804561732683036356539947067543003) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f3f96d6afacafc6a
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (15589640098692789021473958647671059130494105217668312115592939140709729144484252831291142748865156444328808776635732164632944080298284573538383388410152652468773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15589640098692789021473958647671059130494105217668312115592939140709729144484252831291142748865156444328808776635732164632944080298284573538383388410152652468773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G033082P07AtanDown * q11EdgeS001G033082P07AtanH0) - ((q11EdgeS001G033082P07AtanDown * q11EdgeS001G033082P07AtanP6) / (13 : Rat))) = q11EdgeS001G033082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (15589640098836176417565132626918562169072393331303339337469164855835258444920299313099689763527568294045342145411644855542605060804561732683036356539947067543003 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15589640098836176417565132626918562169072393331303339337469164855835258444920299313099689763527568294045342145411644855542605060804561732683036356539947067543003 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G033082P07AtanDown * q11EdgeS001G033082P07AtanH0) + ((q11EdgeS001G033082P07AtanDown * q11EdgeS001G033082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G033082P07AtanUp - q11EdgeS001G033082P07AtanDown)) = q11EdgeS001G033082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e1f3acddf8b1ac04 : q11EdgeS001G033082P07AtanShifted.lo = N3.frac (15589640098692789021473958647671059130494105217668312115592939140709729144484252831291142748865156444328808776635732164632944080298284573538383388410152652468773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G033082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_45b6fe17d662667a : q11EdgeS001G033082P07AtanShifted.hi = N3.frac (15589640098836176417565132626918562169072393331303339337469164855835258444920299313099689763527568294045342145411644855542605060804561732683036356539947067543003) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G033082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P07AtanShifted_exact : atanS q11EdgeS001G033082P07AtanReduced = q11EdgeS001G033082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G033082P07AtanReduced q11EdgeS001G033082P07AtanRatio q11EdgeS001G033082P07AtanIndex q11EdgeS001G033082P07AtanSeries q11EdgeS001G033082P07AtanShifted
    q11EdgeS001G033082P07AtanIndex_exact q11EdgeS001G033082P07AtanRatio_exact q11EdgeS001G033082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P07AtanSeries.lo = N3.frac (15589640098692789021473958647671059130494105217668312115592939140709729144484252831291142748865156444328808776635732164632944080298284573538383388410152652468773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e9107cdf1b914ff
  have hBridge5 : q11EdgeS001G033082P07AtanSeries.hi = N3.frac (15589640098836176417565132626918562169072393331303339337469164855835258444920299313099689763527568294045342145411644855542605060804561732683036356539947067543003) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f3f96d6afacafc6a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (15589640098692789021473958647671059130494105217668312115592939140709729144484252831291142748865156444328808776635732164632944080298284573538383388410152652468773 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15589640098692789021473958647671059130494105217668312115592939140709729144484252831291142748865156444328808776635732164632944080298284573538383388410152652468773 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G033082P07AtanSeries.lo) = N3.frac (15589640098692789021473958647671059130494105217668312115592939140709729144484252831291142748865156444328808776635732164632944080298284573538383388410152652468773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (15589640098836176417565132626918562169072393331303339337469164855835258444920299313099689763527568294045342145411644855542605060804561732683036356539947067543003 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15589640098836176417565132626918562169072393331303339337469164855835258444920299313099689763527568294045342145411644855542605060804561732683036356539947067543003 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G033082P07AtanSeries.hi) = N3.frac (15589640098836176417565132626918562169072393331303339337469164855835258444920299313099689763527568294045342145411644855542605060804561732683036356539947067543003) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G033082P07AtanShifted.lo = N3.frac (15589640098692789021473958647671059130494105217668312115592939140709729144484252831291142748865156444328808776635732164632944080298284573538383388410152652468773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e1f3acddf8b1ac04
  have hBridge17 : q11EdgeS001G033082P07AtanShifted.hi = N3.frac (15589640098836176417565132626918562169072393331303339337469164855835258444920299313099689763527568294045342145411644855542605060804561732683036356539947067543003) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_45b6fe17d662667a
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (15589640098692789021473958647671059130494105217668312115592939140709729144484252831291142748865156444328808776635732164632944080298284573538383388410152652468773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15589640098692789021473958647671059130494105217668312115592939140709729144484252831291142748865156444328808776635732164632944080298284573538383388410152652468773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G033082P07AtanSeries.lo) = q11EdgeS001G033082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (15589640098836176417565132626918562169072393331303339337469164855835258444920299313099689763527568294045342145411644855542605060804561732683036356539947067543003 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15589640098836176417565132626918562169072393331303339337469164855835258444920299313099689763527568294045342145411644855542605060804561732683036356539947067543003 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G033082P07AtanSeries.hi) = q11EdgeS001G033082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G033082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_bb9536e34cd10808 : q11EdgeS001G033082P07AtanPositive.lo = N3.frac (4334925808406558301370014627311846129506301423868398645137180853917987892260427053218031428120155382169334301940223755029685974836244176560458299475145995505504330290423343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G033082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6bf81c1d2cbf9574 : q11EdgeS001G033082P07AtanPositive.hi = N3.frac (4334925808409293198923730066264272302241643209630643453630909110102812211734675567357322790813995035029712283437223509782456241586062030436006821814078271384898355954961405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G033082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P07AtanPositive_exact : atanP q11EdgeS001G033082P07AtanMagnitude = q11EdgeS001G033082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G033082P07AtanMagnitude q11EdgeS001G033082P07AtanReduced q11EdgeS001G033082P07AtanShifted q11EdgeS001G033082P07AtanPositive
    q11EdgeS001G033082P07AtanReduced_exact q11EdgeS001G033082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P07AtanMagnitude = N3.frac (798336754275965525963) (80770574256250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (80770574256250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80770574256249999999 rfl
  have hInt7 : (1 : Int) * 80770574256250000000 < (798336754275965525963 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 717566180019715525962 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G033082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G033082P07AtanShifted.lo = N3.frac (15589640098692789021473958647671059130494105217668312115592939140709729144484252831291142748865156444328808776635732164632944080298284573538383388410152652468773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e1f3acddf8b1ac04
  have hBridge24 : q11EdgeS001G033082P07AtanShifted.hi = N3.frac (15589640098836176417565132626918562169072393331303339337469164855835258444920299313099689763527568294045342145411644855542605060804561732683036356539947067543003) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_45b6fe17d662667a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (15589640098836176417565132626918562169072393331303339337469164855835258444920299313099689763527568294045342145411644855542605060804561732683036356539947067543003 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4334925808406558301370014627311846129506301423868398645137180853917987892260427053218031428120155382169334301940223755029685974836244176560458299475145995505504330290423343057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G033082P07AtanShifted.hi) = N3.frac (4334925808406558301370014627311846129506301423868398645137180853917987892260427053218031428120155382169334301940223755029685974836244176560458299475145995505504330290423343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (15589640098692789021473958647671059130494105217668312115592939140709729144484252831291142748865156444328808776635732164632944080298284573538383388410152652468773 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4334925808409293198923730066264272302241643209630643453630909110102812211734675567357322790813995035029712283437223509782456241586062030436006821814078271384898355954961405999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G033082P07AtanShifted.lo) = N3.frac (4334925808409293198923730066264272302241643209630643453630909110102812211734675567357322790813995035029712283437223509782456241586062030436006821814078271384898355954961405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G033082P07AtanPositive.lo = N3.frac (4334925808406558301370014627311846129506301423868398645137180853917987892260427053218031428120155382169334301940223755029685974836244176560458299475145995505504330290423343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bb9536e34cd10808
  have hBridge46 : q11EdgeS001G033082P07AtanPositive.hi = N3.frac (4334925808409293198923730066264272302241643209630643453630909110102812211734675567357322790813995035029712283437223509782456241586062030436006821814078271384898355954961405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6bf81c1d2cbf9574
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4334925808406558301370014627311846129506301423868398645137180853917987892260427053218031428120155382169334301940223755029685974836244176560458299475145995505504330290423343057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4334925808406558301370014627311846129506301423868398645137180853917987892260427053218031428120155382169334301940223755029685974836244176560458299475145995505504330290423343057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G033082P07AtanShifted.hi) = q11EdgeS001G033082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4334925808409293198923730066264272302241643209630643453630909110102812211734675567357322790813995035029712283437223509782456241586062030436006821814078271384898355954961405999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4334925808409293198923730066264272302241643209630643453630909110102812211734675567357322790813995035029712283437223509782456241586062030436006821814078271384898355954961405999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G033082P07AtanShifted.lo) = q11EdgeS001G033082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G033082P07AtanValue_exact : atanI q11EdgeS001G033082P07AtanArgument = q11EdgeS001G033082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G033082P07AtanArgument q11EdgeS001G033082P07AtanMagnitude q11EdgeS001G033082P07AtanPositive q11EdgeS001G033082P07AtanValue
    q11EdgeS001G033082P07AtanMagnitude_exact q11EdgeS001G033082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P07AtanArgument = N3.frac (798336754275965525963) (80770574256250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (80770574256250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80770574256249999999 rfl
  have hInt7 : (0 : Int) * 80770574256250000000 ≤ (798336754275965525963 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 798336754275965525963 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G033082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G033082P07AtanPositive.lo = N3.frac (4334925808406558301370014627311846129506301423868398645137180853917987892260427053218031428120155382169334301940223755029685974836244176560458299475145995505504330290423343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bb9536e34cd10808
  have hBridge10 : q11EdgeS001G033082P07AtanPositive.hi = N3.frac (4334925808409293198923730066264272302241643209630643453630909110102812211734675567357322790813995035029712283437223509782456241586062030436006821814078271384898355954961405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6bf81c1d2cbf9574
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1616244561903 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4334925808406558301370014627311846129506301423868398645137180853917987892260427053218031428120155382169334301940223755029685974836244176560458299475145995505504330290423343057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 345575229826632150954501654181717507923629781559365979664650012528250299709812699237216873525511104327722075743021977166466224237265168795243600459342690240112748749737951232 rfl
  have hInt13 : (4334925808406558301370014627311846129506301423868398645137180853917987892260427053218031428120155382169334301940223755029685974836244176560458299475145995505504330290423343057 : Int) * 1099511627776 < ((1616244561903 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2603422368827002059740380943690266568308343037720831089180847180989556637471158607257121152650895950849511737987496890805737602184922981806500070045926148159887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G033082P07AtanPositive.lo) = N3.frac (1616244561903) 1099511627776 := root129_rdn_cert (1616244561903 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1616244561905 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4334925808409293198923730066264272302241643209630643453630909110102812211734675567357322790813995035029712283437223509782456241586062030436006821814078271384898355954961405999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 403629292259260619544076465011130738848107273023714555601279832732883658170439187383715891398072939545897870503731548660219864026342939944425359930900866745878453218101428223 rfl
  have hInt17 : (4334925808409293198923730066264272302241643209630643453630909110102812211734675567357322790813995035029712283437223509782456241586062030436006821814078271384898355954961405999 : Int) * 1099511627776 ≤ (1616244561905 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2545368306394373591150806132860853337383865546256482513244217360784923279010532119110622134778334115631335943226787319311983962395845210657318310574367971654121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G033082P07AtanPositive.hi) = N3.frac (1616244561905) 1099511627776 := root129_rup_cert (1616244561905 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G033082P07AtanValue.lo = N3.frac (1616244561903) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G033082P07AtanValue.hi = N3.frac (1616244561905) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1616244561903 : Int) * 1099511627776 = (1616244561903 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G033082P07AtanPositive.lo) = q11EdgeS001G033082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1616244561905 : Int) * 1099511627776 = (1616244561905 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G033082P07AtanPositive.hi) = q11EdgeS001G033082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G033082P07 : EV := ⟨⟨((-211604018629 : Rat) / 274877906944), ((-846416074513 : Rat) / 1099511627776)⟩, ⟨((4238122461 : Rat) / 17179869184), ((542479675011 : Rat) / 2199023255552)⟩, ⟨((1616244561903 : Rat) / 1099511627776), ((1616244561905 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G033082P07AtU_exact : edge q11EdgeS001G033082P07U q11EdgeS001G033082Y = q11EdgeS001G033082P07 := by
  refine q11Edge082_exact q11EdgeS001G033082P07U q11EdgeS001G033082Y q11EdgeS001G033082P07LogArgument q11EdgeS001G033082P07AtanArgument q11EdgeS001G033082P07LogValue q11EdgeS001G033082P07AtanValue q11EdgeS001G033082P07
    q11EdgeS001G033082P07LogArgument_exact q11EdgeS001G033082P07AtanArgument_exact q11EdgeS001G033082P07LogValue_exact q11EdgeS001G033082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P07U = N3.frac (798336754275965525963) (626990468729638075625) := rfl
  have hBridge5 : q11EdgeS001G033082Y = N3.frac (129232918810000000) (1003184749967420921) := rfl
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
  have hInt17 : 0 < (626990468729638075625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 626990468729638075624 rfl
  have hInt18 : (0 : Int) * 626990468729638075625 ≤ (798336754275965525963 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 798336754275965525963 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G033082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003184749967420921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003184749967420920 rfl
  have hInt22 : (0 : Int) * 1003184749967420921 ≤ (129232918810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129232918810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G033082P07LogValue.lo = N3.frac (4238122461) (8589934592) := rfl
  have hBridge25 : q11EdgeS001G033082P07LogValue.hi = N3.frac (542479675011) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4238122461 : Int) * (17179869184 : Int) = (4238122461 : Int) * 2 * 8589934592 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P07LogValue.lo) = N3.frac (4238122461) (17179869184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (542479675011 : Int) * (2199023255552 : Int) = (542479675011 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P07LogValue.hi) = N3.frac (542479675011) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G033082P07AtanValue.lo = N3.frac (1616244561903) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G033082P07AtanValue.hi = N3.frac (1616244561905) (1099511627776) := rfl
  have hInt38 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4238122461 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (-12941746723 : Int) * 17179869184 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P07LogValue.lo) - (1 : Rat)) = N3.frac (-12941746723) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (626990468729638075625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10771614232390024802902999040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (798336754275965525963 : Int) * (-12941746723 : Int) * (10771614232390024802902999040000 : Int) = (-10331872073501433083292626669249 : Int) * 626990468729638075625 * 17179869184 := rfl
  have hBridge47 : (q11EdgeS001G033082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P07LogValue.lo) - (1 : Rat))) = N3.frac (-10331872073501433083292626669249) (10771614232390024802902999040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003184749967420921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8617291385912019842322399232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (129232918810000000 : Int) * (1616244561903 : Int) * (8617291385912019842322399232 : Int) = (1631812517543081391370546875 : Int) * 1003184749967420921 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G033082Y * q11EdgeS001G033082P07AtanValue.lo) = N3.frac (1631812517543081391370546875) (8617291385912019842322399232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10771614232390024802902999040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8617291385912019842322399232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10771614232390024802902999040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10331872073501433083292626669249 : Int) * 8617291385912019842322399232 + (1631812517543081391370546875 : Int) * 10771614232390024802902999040000) * (10771614232390024802902999040000 : Int) = (-8292106426572581344079443075499 : Int) * 10771614232390024802902999040000 * 8617291385912019842322399232 := rfl
  have hBridge57 : ((q11EdgeS001G033082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082P07AtanValue.lo)) = N3.frac (-8292106426572581344079443075499) (10771614232390024802902999040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((542479675011 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1656543580541 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1656543580541) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (626990468729638075625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1378766621745923174771583877120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (798336754275965525963 : Int) * (-1656543580541 : Int) * (1378766621745923174771583877120000 : Int) = (-1322479625405788424398628317085983 : Int) * 626990468729638075625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G033082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P07LogValue.hi) - (1 : Rat))) = N3.frac (-1322479625405788424398628317085983) (1378766621745923174771583877120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003184749967420921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8617291385912019842322399232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (129232918810000000 : Int) * (1616244561905 : Int) * (8617291385912019842322399232 : Int) = (1631812517545100655726953125 : Int) * 1003184749967420921 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G033082Y * q11EdgeS001G033082P07AtanValue.hi) = N3.frac (1631812517545100655726953125) (8617291385912019842322399232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1378766621745923174771583877120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8617291385912019842322399232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1378766621745923174771583877120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1322479625405788424398628317085983 : Int) * 8617291385912019842322399232 + (1631812517545100655726953125 : Int) * 1378766621745923174771583877120000) * (1378766621745923174771583877120000 : Int) = (-1061389622598572319482315817085983 : Int) * 1378766621745923174771583877120000 * 8617291385912019842322399232 := rfl
  have hBridge77 : ((q11EdgeS001G033082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082P07AtanValue.hi)) = N3.frac (-1061389622598572319482315817085983) (1378766621745923174771583877120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10771614232390024802902999040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-846416074516 : Int) * 10771614232390024802902999040000 ≤ (-8292106426572581344079443075499 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7591840110074652359079311179776 rfl
  have hInt80 : (-8292106426572581344079443075499 : Int) * 1099511627776 < ((-846416074516 : Int)+1) * 10771614232390024802902999040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3179774122315372443823687860223 rfl
  have hBridge81 : (rdn ((q11EdgeS001G033082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082P07AtanValue.lo))) = N3.frac (-846416074516) 1099511627776 := root129_rdn_cert (-846416074516 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1378766621745923174771583877120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-846416074513 : Int)-1) * 1378766621745923174771583877120000 < (-1061389622598572319482315817085983 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1202796665527402175882298436616191 rfl
  have hInt84 : (-1061389622598572319482315817085983 : Int) * 1099511627776 ≤ (-846416074513 : Int) * 1378766621745923174771583877120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 175969956218520998889285440503808 rfl
  have hBridge85 : (rup ((q11EdgeS001G033082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082P07AtanValue.hi))) = N3.frac (-846416074513) 1099511627776 := root129_rup_cert (-846416074513 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G033082P07.g.lo = N3.frac (-211604018629) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-846416074516 : Int) * 274877906944 = (-211604018629 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G033082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082P07AtanValue.lo))) = q11EdgeS001G033082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G033082P07.g.hi = N3.frac (-846416074513) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-846416074513 : Int) * 1099511627776 = (-846416074513 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G033082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082P07AtanValue.hi))) = q11EdgeS001G033082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G033082P07.l.lo = N3.frac (4238122461) (17179869184) := rfl
  have hInt97 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4238122461 : Int) * 17179869184 = (4238122461 : Int) * 17179869184 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P07LogValue.lo) = q11EdgeS001G033082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G033082P07.l.hi = N3.frac (542479675011) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (542479675011 : Int) * 2199023255552 = (542479675011 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P07LogValue.hi) = q11EdgeS001G033082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G033082P07.a.lo = N3.frac (1616244561903) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1616244561903 : Int) * 1099511627776 = (1616244561903 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G033082P07AtanValue.lo = q11EdgeS001G033082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G033082P07.a.hi = N3.frac (1616244561905) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1616244561905 : Int) * 1099511627776 = (1616244561905 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G033082P07AtanValue.hi = q11EdgeS001G033082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G033082P07_exact : edge (q11EdgeS001G033082X - pinnedEdge 7) q11EdgeS001G033082Y = q11EdgeS001G033082P07 := by
  rw [q11EdgeS001G033082P07U_exact]
  exact q11EdgeS001G033082P07AtU_exact

end Li2Lean.P0.Q11Data
end
