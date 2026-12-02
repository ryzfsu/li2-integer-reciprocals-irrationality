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
def q11EdgeS001G033082P03U : Rat := ((2223663977281569127551 : Rat) / 1253980937459276151250)
def q11EdgeS001G033082P03LogArgument : Rat := ((4970777026522424361982891284243831307257601 : Rat) / 1572468191511245046183392025607012876562500)
def q11EdgeS001G033082P03AtanArgument : Rat := ((2223663977281569127551 : Rat) / 161541148512500000000)
theorem q11EdgeS001G033082P03U_exact : q11EdgeS001G033082X - pinnedEdge 3 = q11EdgeS001G033082P03U := by
  have hBridge1 : q11EdgeS001G033082X = N3.frac (12029608252774466888329) (5015923749837104605000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1253980937459276151250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029608252774466888329 : Int) * 32 - (20 : Int) * 5015923749837104605000) * (1253980937459276151250 : Int) = (2223663977281569127551 : Int) * 5015923749837104605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G033082X - pinnedEdge 3) = N3.frac (2223663977281569127551) (1253980937459276151250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G033082P03U = N3.frac (2223663977281569127551) (1253980937459276151250) := rfl
  have hInt9 : (1253980937459276151250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1253980937459276151250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2223663977281569127551 : Int) * 1253980937459276151250 = (2223663977281569127551 : Int) * 1253980937459276151250 := rfl
  have hBridge12 : (q11EdgeS001G033082X - pinnedEdge 3) = q11EdgeS001G033082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G033082P03LogArgument_exact : q11EdgeS001G033082P03U ^ 2 + q11EdgeS001G033082Y ^ 2 = q11EdgeS001G033082P03LogArgument := by
  have hBridge1 : q11EdgeS001G033082P03U = N3.frac (2223663977281569127551) (1253980937459276151250) := rfl
  have hInt2 : (1253980937459276151250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1253980937459276151250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1572468191511245046183392025607012876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2223663977281569127551 : Int) * (2223663977281569127551 : Int) * (1572468191511245046183392025607012876562500 : Int) = (4944681483859686781020235034243831307257601 : Int) * 1253980937459276151250 * 1253980937459276151250 := rfl
  have hBridge6 : (q11EdgeS001G033082P03U * q11EdgeS001G033082P03U) = N3.frac (4944681483859686781020235034243831307257601) (1572468191511245046183392025607012876562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P03U ^ 2) = (q11EdgeS001G033082P03U * q11EdgeS001G033082P03U) := pow_two q11EdgeS001G033082P03U
  have hBridge8 : (q11EdgeS001G033082P03U ^ 2) = N3.frac (4944681483859686781020235034243831307257601) (1572468191511245046183392025607012876562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082Y = N3.frac (129232918810000000) (1003184749967420921) := rfl
  have hInt10 : (1003184749967420921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1003184749967420921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1006379642567196829557370896388488241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (129232918810000000 : Int) * (129232918810000000 : Int) * (1006379642567196829557370896388488241 : Int) = (16701147304152051816100000000000000 : Int) * 1003184749967420921 * 1003184749967420921 := rfl
  have hBridge14 : (q11EdgeS001G033082Y * q11EdgeS001G033082Y) = N3.frac (16701147304152051816100000000000000) (1006379642567196829557370896388488241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G033082Y ^ 2) = (q11EdgeS001G033082Y * q11EdgeS001G033082Y) := pow_two q11EdgeS001G033082Y
  have hBridge16 : (q11EdgeS001G033082Y ^ 2) = N3.frac (16701147304152051816100000000000000) (1006379642567196829557370896388488241) := hBridge15.trans hBridge14
  have hInt17 : (1572468191511245046183392025607012876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1006379642567196829557370896388488241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1572468191511245046183392025607012876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4944681483859686781020235034243831307257601 : Int) * 1006379642567196829557370896388488241 + (16701147304152051816100000000000000 : Int) * 1572468191511245046183392025607012876562500) * (1572468191511245046183392025607012876562500 : Int) = (4970777026522424361982891284243831307257601 : Int) * 1572468191511245046183392025607012876562500 * 1006379642567196829557370896388488241 := rfl
  have hBridge21 : ((q11EdgeS001G033082P03U ^ 2) + (q11EdgeS001G033082Y ^ 2)) = N3.frac (4970777026522424361982891284243831307257601) (1572468191511245046183392025607012876562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G033082P03LogArgument = N3.frac (4970777026522424361982891284243831307257601) (1572468191511245046183392025607012876562500) := rfl
  have hInt23 : (1572468191511245046183392025607012876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1572468191511245046183392025607012876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4970777026522424361982891284243831307257601 : Int) * 1572468191511245046183392025607012876562500 = (4970777026522424361982891284243831307257601 : Int) * 1572468191511245046183392025607012876562500 := rfl
  have hBridge26 : ((q11EdgeS001G033082P03U ^ 2) + (q11EdgeS001G033082Y ^ 2)) = q11EdgeS001G033082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G033082P03AtanArgument_exact : q11EdgeS001G033082P03U / q11EdgeS001G033082Y = q11EdgeS001G033082P03AtanArgument := by
  have hBridge1 : q11EdgeS001G033082P03U = N3.frac (2223663977281569127551) (1253980937459276151250) := rfl
  have hBridge2 : q11EdgeS001G033082Y = N3.frac (129232918810000000) (1003184749967420921) := rfl
  have hInt3 : (1253980937459276151250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003184749967420921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (161541148512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (129232918810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2223663977281569127551 : Int) * 1003184749967420921 * (161541148512500000000 : Int) = (2223663977281569127551 : Int) * 1253980937459276151250 * (129232918810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G033082P03U / q11EdgeS001G033082Y) = N3.frac (2223663977281569127551) (161541148512500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G033082P03AtanArgument = N3.frac (2223663977281569127551) (161541148512500000000) := rfl
  have hInt10 : (161541148512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (161541148512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2223663977281569127551 : Int) * 161541148512500000000 = (2223663977281569127551 : Int) * 161541148512500000000 := rfl
  have hBridge13 : (q11EdgeS001G033082P03U / q11EdgeS001G033082Y) = q11EdgeS001G033082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G033082P03LogK : Int := 2
def q11EdgeS001G033082P03LogDown : Rat := ((434462456001 : Rat) / 549755813888)
def q11EdgeS001G033082P03LogUp : Rat := ((868924912003 : Rat) / 1099511627776)
def q11EdgeS001G033082P03LogY : Rat := ((-115293357887 : Rat) / 984218269889)
theorem q11EdgeS001G033082P03LogK_exact : logRed q11EdgeS001G033082P03LogArgument = q11EdgeS001G033082P03LogK := by
  have hBridge1 : q11EdgeS001G033082P03LogArgument = N3.frac (4970777026522424361982891284243831307257601) (1572468191511245046183392025607012876562500) := rfl
  have hInt2 : (1572468191511245046183392025607012876562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-55573575695987832332128988154690656747599 : Int) * 4970777026522424361982891284243831307257601 + (175675320392861371318283493364766308124948 : Int) * 1572468191511245046183392025607012876562500 = 1 := rfl
  have hBridge4 : q11EdgeS001G033082P03LogArgument.num = (4970777026522424361982891284243831307257601 : Int) ∧ q11EdgeS001G033082P03LogArgument.den = (1572468191511245046183392025607012876562500 : Nat) := N3.canonical hInt2 (-55573575695987832332128988154690656747599) (175675320392861371318283493364766308124948) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4970777026522424361982891284243831307257601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4970777026522424361982891284243831307257601 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4970777026522424361982891284243831307257601 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1572468191511245046183392025607012876562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1572468191511245046183392025607012876562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1572468191511245046183392025607012876562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1572468191511245046183392025607012876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3144936383022490092366784051214025753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4970777026522424361982891284243831307257601 : Int) * 1 * (3144936383022490092366784051214025753125000 : Int) = (4970777026522424361982891284243831307257601 : Int) * 1572468191511245046183392025607012876562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G033082P03LogArgument / pow2z (1 : Int)) = N3.frac (4970777026522424361982891284243831307257601) (3144936383022490092366784051214025753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3144936383022490092366784051214025753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3144936383022490092366784051214025753124999 rfl
  have hInt41 : (4 : Int) * 3144936383022490092366784051214025753125000 < (4970777026522424361982891284243831307257601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2332585547477312716481537647875390909272802 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G033082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G033082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G033082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4970777026522424361982891284243831307257601 : Int) - (Nat.log2 1572468191511245046183392025607012876562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G033082P03LogArgument (1) he hBridge42
theorem q11EdgeS001G033082P03LogDown_exact : rdn (q11EdgeS001G033082P03LogArgument / pow2z q11EdgeS001G033082P03LogK) = q11EdgeS001G033082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G033082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G033082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G033082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P03LogArgument = N3.frac (4970777026522424361982891284243831307257601) (1572468191511245046183392025607012876562500) := rfl
  have hInt10 : (1572468191511245046183392025607012876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6289872766044980184733568102428051506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4970777026522424361982891284243831307257601 : Int) * 1 * (6289872766044980184733568102428051506250000 : Int) = (4970777026522424361982891284243831307257601 : Int) * 1572468191511245046183392025607012876562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P03LogArgument / pow2z q11EdgeS001G033082P03LogK) = N3.frac (4970777026522424361982891284243831307257601) (6289872766044980184733568102428051506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6289872766044980184733568102428051506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (868924912002 : Int) * 6289872766044980184733568102428051506250000 ≤ (4970777026522424361982891284243831307257601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3805194216197679784009284324950075046225376 rfl
  have hInt18 : (4970777026522424361982891284243831307257601 : Int) * 1099511627776 < ((868924912002 : Int)+1) * 6289872766044980184733568102428051506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2484678549847300400724283777477976460024623 rfl
  have hBridge19 : (rdn (q11EdgeS001G033082P03LogArgument / pow2z q11EdgeS001G033082P03LogK)) = N3.frac (868924912002) 1099511627776 := root129_rdn_cert (868924912002 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G033082P03LogDown = N3.frac (434462456001) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (868924912002 : Int) * 549755813888 = (434462456001 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G033082P03LogArgument / pow2z q11EdgeS001G033082P03LogK)) = q11EdgeS001G033082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G033082P03LogUp_exact : rup (q11EdgeS001G033082P03LogArgument / pow2z q11EdgeS001G033082P03LogK) = q11EdgeS001G033082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G033082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G033082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G033082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P03LogArgument = N3.frac (4970777026522424361982891284243831307257601) (1572468191511245046183392025607012876562500) := rfl
  have hInt10 : (1572468191511245046183392025607012876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6289872766044980184733568102428051506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4970777026522424361982891284243831307257601 : Int) * 1 * (6289872766044980184733568102428051506250000 : Int) = (4970777026522424361982891284243831307257601 : Int) * 1572468191511245046183392025607012876562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P03LogArgument / pow2z q11EdgeS001G033082P03LogK) = N3.frac (4970777026522424361982891284243831307257601) (6289872766044980184733568102428051506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6289872766044980184733568102428051506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((868924912003 : Int)-1) * 6289872766044980184733568102428051506250000 < (4970777026522424361982891284243831307257601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3805194216197679784009284324950075046225375 rfl
  have hInt18 : (4970777026522424361982891284243831307257601 : Int) * 1099511627776 ≤ (868924912003 : Int) * 6289872766044980184733568102428051506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2484678549847300400724283777477976460024624 rfl
  have hBridge19 : (rup (q11EdgeS001G033082P03LogArgument / pow2z q11EdgeS001G033082P03LogK)) = N3.frac (868924912003) 1099511627776 := root129_rup_cert (868924912003 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G033082P03LogUp = N3.frac (868924912003) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (868924912003 : Int) * 1099511627776 = (868924912003 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G033082P03LogArgument / pow2z q11EdgeS001G033082P03LogK)) = q11EdgeS001G033082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G033082P03LogY_exact : logCoordinate q11EdgeS001G033082P03LogDown = q11EdgeS001G033082P03LogY := by
  have hBridge1 : q11EdgeS001G033082P03LogDown = N3.frac (434462456001) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((434462456001 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-115293357887 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G033082P03LogDown - (1 : Rat)) = N3.frac (-115293357887) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((434462456001 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (984218269889 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G033082P03LogDown + (1 : Rat)) = N3.frac (984218269889) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (984218269889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (984218269889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-115293357887 : Int) * 549755813888 * (984218269889 : Int) = (-115293357887 : Int) * 549755813888 * (984218269889 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G033082P03LogDown - (1 : Rat)) / (q11EdgeS001G033082P03LogDown + (1 : Rat))) = N3.frac (-115293357887) (984218269889) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G033082P03LogDown = ((q11EdgeS001G033082P03LogDown - (1 : Rat)) / (q11EdgeS001G033082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G033082P03LogDown = N3.frac (-115293357887) (984218269889) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G033082P03LogY = N3.frac (-115293357887) (984218269889) := rfl
  have hInt23 : (984218269889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (984218269889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-115293357887 : Int) * 984218269889 = (-115293357887 : Int) * 984218269889 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G033082P03LogDown = q11EdgeS001G033082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G033082P03LogH0 : Rat := ((2969038832007726798092435467789815709798967857682646720941611235530718859328309056738567689156943861049528560410529143898988 : Rat) / 2955408132688423929142680133903038492456167047123383933167663554855044179358723079590759724710811715734414968992330624307465)
def q11EdgeS001G033082P03LogH1 : Rat := ((1025438364606575999088548399255777353148840046626121591516655841879125484610666114075358685269188067 : Rat) / 3050946689201052289860787214103051476916199879261578717969613331545409428147906387740173710041334665)
def q11EdgeS001G033082P03LogH2 : Rat := ((636155556793133975924637367384577270692082263606623100162717298077701060448 : Rat) / 3149573690818625811988503002145530670438787846250834803585851296710474937865)
def q11EdgeS001G033082P03LogH3 : Rat := ((93899435373570075720868808330025154001297592520175 : Rat) / 650277795348469397031521111071592903278986880639413)
def q11EdgeS001G033082P03LogH4 : Rat := ((10775174655971999670738452 : Rat) / 95899874675546347963159779)
def q11EdgeS001G033082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G033082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G033082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G033082P03LogP1 : Rat := ((13292558372859865104769 : Rat) / 968685602783296444072321)
def q11EdgeS001G033082P03LogP2 : Rat := ((176692108095886904579115024150535403346543361 : Rat) / 938351797039638379554864518140826700258278327041)
def q11EdgeS001G033082P03LogP3 : Rat := ((2348690160888241830268005816927077410126993860347587472320266388609 : Rat) / 908967876138131547471429437848638000126634299062289986604863289093932161)
def q11EdgeS001G033082P03LogP4 : Rat := ((31220101063368582608551671253022329278596352672447743442515873305817826130311267053176321 : Rat) / 880504095007518698372521562511703167941183226338117956123986531470536631500117283619097751815681)
def q11EdgeS001G033082P03LogP5 : Rat := ((414995015791411230746829311101719007472476758797846494809278024509016605164361971276394598391970007150894974849 : Rat) / 852931640025519171469748956393373302296152105951914555026742728673894424057351538121431377982918244079196239247425865601)
def q11EdgeS001G033082P03LogP6 : Rat := ((5516345471853235293690684399116633156074841208910059002235550966713709127682253070313277357727375066129425834348914372568651004954881 : Rat) / 826222599851065654646477098017152749260980172166036263859248328623432398659646256106760933993772064135158936708589850480809244699498308870129921)
theorem q11EdgeS001G033082P03LogH6_exact : hsum (q11EdgeS001G033082P03LogY ^ 2) 6 0 = q11EdgeS001G033082P03LogH6 := by
  have hBridge1 : q11EdgeS001G033082P03LogY = N3.frac (-115293357887) (984218269889) := rfl
  have hInt2 : (984218269889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984218269889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (968685602783296444072321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115293357887 : Int) * (-115293357887 : Int) * (968685602783296444072321 : Int) = (13292558372859865104769 : Int) * 984218269889 * 984218269889 := rfl
  have hBridge6 : (q11EdgeS001G033082P03LogY * q11EdgeS001G033082P03LogY) = N3.frac (13292558372859865104769) (968685602783296444072321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P03LogY ^ 2) = (q11EdgeS001G033082P03LogY * q11EdgeS001G033082P03LogY) := pow_two q11EdgeS001G033082P03LogY
  have hBridge8 : (q11EdgeS001G033082P03LogY ^ 2) = N3.frac (13292558372859865104769) (968685602783296444072321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G033082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G033082P03LogH5_exact : hsum (q11EdgeS001G033082P03LogY ^ 2) 5 1 = q11EdgeS001G033082P03LogH5 := by
  have hBridge1 : q11EdgeS001G033082P03LogY = N3.frac (-115293357887) (984218269889) := rfl
  have hInt2 : (984218269889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984218269889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (968685602783296444072321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115293357887 : Int) * (-115293357887 : Int) * (968685602783296444072321 : Int) = (13292558372859865104769 : Int) * 984218269889 * 984218269889 := rfl
  have hBridge6 : (q11EdgeS001G033082P03LogY * q11EdgeS001G033082P03LogY) = N3.frac (13292558372859865104769) (968685602783296444072321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P03LogY ^ 2) = (q11EdgeS001G033082P03LogY * q11EdgeS001G033082P03LogY) := pow_two q11EdgeS001G033082P03LogY
  have hBridge8 : (q11EdgeS001G033082P03LogY ^ 2) = N3.frac (13292558372859865104769) (968685602783296444072321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (968685602783296444072321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13292558372859865104769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 968685602783296444072321 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G033082P03LogY ^ 2) * q11EdgeS001G033082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G033082P03LogY ^ 2) * q11EdgeS001G033082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G033082P03LogY ^ 2) * q11EdgeS001G033082P03LogH6)) = q11EdgeS001G033082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082P03LogY ^ 2) 5 0 q11EdgeS001G033082P03LogH6 q11EdgeS001G033082P03LogH5 q11EdgeS001G033082P03LogH6_exact hBridge32
theorem q11EdgeS001G033082P03LogH4_exact : hsum (q11EdgeS001G033082P03LogY ^ 2) 4 2 = q11EdgeS001G033082P03LogH4 := by
  have hBridge1 : q11EdgeS001G033082P03LogY = N3.frac (-115293357887) (984218269889) := rfl
  have hInt2 : (984218269889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984218269889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (968685602783296444072321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115293357887 : Int) * (-115293357887 : Int) * (968685602783296444072321 : Int) = (13292558372859865104769 : Int) * 984218269889 * 984218269889 := rfl
  have hBridge6 : (q11EdgeS001G033082P03LogY * q11EdgeS001G033082P03LogY) = N3.frac (13292558372859865104769) (968685602783296444072321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P03LogY ^ 2) = (q11EdgeS001G033082P03LogY * q11EdgeS001G033082P03LogY) := pow_two q11EdgeS001G033082P03LogY
  have hBridge8 : (q11EdgeS001G033082P03LogY ^ 2) = N3.frac (13292558372859865104769) (968685602783296444072321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P03LogH4 = N3.frac (10775174655971999670738452) (95899874675546347963159779) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (968685602783296444072321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10655541630616260884795531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13292558372859865104769 : Int) * (1 : Int) * (10655541630616260884795531 : Int) = (13292558372859865104769 : Int) * 968685602783296444072321 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G033082P03LogY ^ 2) * q11EdgeS001G033082P03LogH5) = N3.frac (13292558372859865104769) (10655541630616260884795531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10655541630616260884795531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (95899874675546347963159779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10655541630616260884795531 + (13292558372859865104769 : Int) * 9) * (95899874675546347963159779 : Int) = (10775174655971999670738452 : Int) * 9 * 10655541630616260884795531 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G033082P03LogY ^ 2) * q11EdgeS001G033082P03LogH5)) = N3.frac (10775174655971999670738452) (95899874675546347963159779) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (95899874675546347963159779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (95899874675546347963159779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10775174655971999670738452 : Int) * 95899874675546347963159779 = (10775174655971999670738452 : Int) * 95899874675546347963159779 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G033082P03LogY ^ 2) * q11EdgeS001G033082P03LogH5)) = q11EdgeS001G033082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082P03LogY ^ 2) 4 1 q11EdgeS001G033082P03LogH5 q11EdgeS001G033082P03LogH4 q11EdgeS001G033082P03LogH5_exact hBridge32
theorem q11EdgeS001G033082P03LogH3_exact : hsum (q11EdgeS001G033082P03LogY ^ 2) 3 3 = q11EdgeS001G033082P03LogH3 := by
  have hBridge1 : q11EdgeS001G033082P03LogY = N3.frac (-115293357887) (984218269889) := rfl
  have hInt2 : (984218269889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984218269889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (968685602783296444072321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115293357887 : Int) * (-115293357887 : Int) * (968685602783296444072321 : Int) = (13292558372859865104769 : Int) * 984218269889 * 984218269889 := rfl
  have hBridge6 : (q11EdgeS001G033082P03LogY * q11EdgeS001G033082P03LogY) = N3.frac (13292558372859865104769) (968685602783296444072321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P03LogY ^ 2) = (q11EdgeS001G033082P03LogY * q11EdgeS001G033082P03LogY) := pow_two q11EdgeS001G033082P03LogY
  have hBridge8 : (q11EdgeS001G033082P03LogY ^ 2) = N3.frac (13292558372859865104769) (968685602783296444072321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P03LogH3 = N3.frac (93899435373570075720868808330025154001297592520175) (650277795348469397031521111071592903278986880639413) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082P03LogH4 = N3.frac (10775174655971999670738452) (95899874675546347963159779) := rfl
  have hInt19 : (968685602783296444072321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (95899874675546347963159779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (92896827906924199575931587295941843325569554377059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13292558372859865104769 : Int) * (10775174655971999670738452 : Int) * (92896827906924199575931587295941843325569554377059 : Int) = (143229638092268020705317290583330096532576877588 : Int) * 968685602783296444072321 * 95899874675546347963159779 := rfl
  have hBridge23 : ((q11EdgeS001G033082P03LogY ^ 2) * q11EdgeS001G033082P03LogH4) = N3.frac (143229638092268020705317290583330096532576877588) (92896827906924199575931587295941843325569554377059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (92896827906924199575931587295941843325569554377059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (650277795348469397031521111071592903278986880639413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 92896827906924199575931587295941843325569554377059 + (143229638092268020705317290583330096532576877588 : Int) * 7) * (650277795348469397031521111071592903278986880639413 : Int) = (93899435373570075720868808330025154001297592520175 : Int) * 7 * 92896827906924199575931587295941843325569554377059 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G033082P03LogY ^ 2) * q11EdgeS001G033082P03LogH4)) = N3.frac (93899435373570075720868808330025154001297592520175) (650277795348469397031521111071592903278986880639413) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (650277795348469397031521111071592903278986880639413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (650277795348469397031521111071592903278986880639413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (93899435373570075720868808330025154001297592520175 : Int) * 650277795348469397031521111071592903278986880639413 = (93899435373570075720868808330025154001297592520175 : Int) * 650277795348469397031521111071592903278986880639413 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G033082P03LogY ^ 2) * q11EdgeS001G033082P03LogH4)) = q11EdgeS001G033082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082P03LogY ^ 2) 3 2 q11EdgeS001G033082P03LogH4 q11EdgeS001G033082P03LogH3 q11EdgeS001G033082P03LogH4_exact hBridge32
theorem q11EdgeS001G033082P03LogH2_exact : hsum (q11EdgeS001G033082P03LogY ^ 2) 2 4 = q11EdgeS001G033082P03LogH2 := by
  have hBridge1 : q11EdgeS001G033082P03LogY = N3.frac (-115293357887) (984218269889) := rfl
  have hInt2 : (984218269889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984218269889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (968685602783296444072321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115293357887 : Int) * (-115293357887 : Int) * (968685602783296444072321 : Int) = (13292558372859865104769 : Int) * 984218269889 * 984218269889 := rfl
  have hBridge6 : (q11EdgeS001G033082P03LogY * q11EdgeS001G033082P03LogY) = N3.frac (13292558372859865104769) (968685602783296444072321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P03LogY ^ 2) = (q11EdgeS001G033082P03LogY * q11EdgeS001G033082P03LogY) := pow_two q11EdgeS001G033082P03LogY
  have hBridge8 : (q11EdgeS001G033082P03LogY ^ 2) = N3.frac (13292558372859865104769) (968685602783296444072321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P03LogH2 = N3.frac (636155556793133975924637367384577270692082263606623100162717298077701060448) (3149573690818625811988503002145530670438787846250834803585851296710474937865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082P03LogH3 = N3.frac (93899435373570075720868808330025154001297592520175) (650277795348469397031521111071592903278986880639413) := rfl
  have hInt19 : (968685602783296444072321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (650277795348469397031521111071592903278986880639413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (629914738163725162397700600429106134087757569250166960717170259342094987573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13292558372859865104769 : Int) * (93899435373570075720868808330025154001297592520175 : Int) * (629914738163725162397700600429106134087757569250166960717170259342094987573 : Int) = (1248163725881762705387353391094227320864938871291227889109407747121214575 : Int) * 968685602783296444072321 * 650277795348469397031521111071592903278986880639413 := rfl
  have hBridge23 : ((q11EdgeS001G033082P03LogY ^ 2) * q11EdgeS001G033082P03LogH3) = N3.frac (1248163725881762705387353391094227320864938871291227889109407747121214575) (629914738163725162397700600429106134087757569250166960717170259342094987573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (629914738163725162397700600429106134087757569250166960717170259342094987573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3149573690818625811988503002145530670438787846250834803585851296710474937865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 629914738163725162397700600429106134087757569250166960717170259342094987573 + (1248163725881762705387353391094227320864938871291227889109407747121214575 : Int) * 5) * (3149573690818625811988503002145530670438787846250834803585851296710474937865 : Int) = (636155556793133975924637367384577270692082263606623100162717298077701060448 : Int) * 5 * 629914738163725162397700600429106134087757569250166960717170259342094987573 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G033082P03LogY ^ 2) * q11EdgeS001G033082P03LogH3)) = N3.frac (636155556793133975924637367384577270692082263606623100162717298077701060448) (3149573690818625811988503002145530670438787846250834803585851296710474937865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3149573690818625811988503002145530670438787846250834803585851296710474937865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3149573690818625811988503002145530670438787846250834803585851296710474937865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (636155556793133975924637367384577270692082263606623100162717298077701060448 : Int) * 3149573690818625811988503002145530670438787846250834803585851296710474937865 = (636155556793133975924637367384577270692082263606623100162717298077701060448 : Int) * 3149573690818625811988503002145530670438787846250834803585851296710474937865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G033082P03LogY ^ 2) * q11EdgeS001G033082P03LogH3)) = q11EdgeS001G033082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082P03LogY ^ 2) 2 3 q11EdgeS001G033082P03LogH3 q11EdgeS001G033082P03LogH2 q11EdgeS001G033082P03LogH3_exact hBridge32
theorem q11EdgeS001G033082P03LogH1_exact : hsum (q11EdgeS001G033082P03LogY ^ 2) 1 5 = q11EdgeS001G033082P03LogH1 := by
  have hBridge1 : q11EdgeS001G033082P03LogY = N3.frac (-115293357887) (984218269889) := rfl
  have hInt2 : (984218269889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984218269889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (968685602783296444072321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115293357887 : Int) * (-115293357887 : Int) * (968685602783296444072321 : Int) = (13292558372859865104769 : Int) * 984218269889 * 984218269889 := rfl
  have hBridge6 : (q11EdgeS001G033082P03LogY * q11EdgeS001G033082P03LogY) = N3.frac (13292558372859865104769) (968685602783296444072321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P03LogY ^ 2) = (q11EdgeS001G033082P03LogY * q11EdgeS001G033082P03LogY) := pow_two q11EdgeS001G033082P03LogY
  have hBridge8 : (q11EdgeS001G033082P03LogY ^ 2) = N3.frac (13292558372859865104769) (968685602783296444072321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P03LogH1 = N3.frac (1025438364606575999088548399255777353148840046626121591516655841879125484610666114075358685269188067) (3050946689201052289860787214103051476916199879261578717969613331545409428147906387740173710041334665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082P03LogH2 = N3.frac (636155556793133975924637367384577270692082263606623100162717298077701060448) (3149573690818625811988503002145530670438787846250834803585851296710474937865) := rfl
  have hInt19 : (968685602783296444072321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3149573690818625811988503002145530670438787846250834803585851296710474937865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3050946689201052289860787214103051476916199879261578717969613331545409428147906387740173710041334665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13292558372859865104769 : Int) * (636155556793133975924637367384577270692082263606623100162717298077701060448 : Int) * (3050946689201052289860787214103051476916199879261578717969613331545409428147906387740173710041334665 : Int) = (8456134872891902468285994554760194176773420205595352193451398030655675228030651495300781922076512 : Int) * 968685602783296444072321 * 3149573690818625811988503002145530670438787846250834803585851296710474937865 := rfl
  have hBridge23 : ((q11EdgeS001G033082P03LogY ^ 2) * q11EdgeS001G033082P03LogH2) = N3.frac (8456134872891902468285994554760194176773420205595352193451398030655675228030651495300781922076512) (3050946689201052289860787214103051476916199879261578717969613331545409428147906387740173710041334665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3050946689201052289860787214103051476916199879261578717969613331545409428147906387740173710041334665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3050946689201052289860787214103051476916199879261578717969613331545409428147906387740173710041334665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3050946689201052289860787214103051476916199879261578717969613331545409428147906387740173710041334665 + (8456134872891902468285994554760194176773420205595352193451398030655675228030651495300781922076512 : Int) * 3) * (3050946689201052289860787214103051476916199879261578717969613331545409428147906387740173710041334665 : Int) = (1025438364606575999088548399255777353148840046626121591516655841879125484610666114075358685269188067 : Int) * 3 * 3050946689201052289860787214103051476916199879261578717969613331545409428147906387740173710041334665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G033082P03LogY ^ 2) * q11EdgeS001G033082P03LogH2)) = N3.frac (1025438364606575999088548399255777353148840046626121591516655841879125484610666114075358685269188067) (3050946689201052289860787214103051476916199879261578717969613331545409428147906387740173710041334665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3050946689201052289860787214103051476916199879261578717969613331545409428147906387740173710041334665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3050946689201052289860787214103051476916199879261578717969613331545409428147906387740173710041334665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1025438364606575999088548399255777353148840046626121591516655841879125484610666114075358685269188067 : Int) * 3050946689201052289860787214103051476916199879261578717969613331545409428147906387740173710041334665 = (1025438364606575999088548399255777353148840046626121591516655841879125484610666114075358685269188067 : Int) * 3050946689201052289860787214103051476916199879261578717969613331545409428147906387740173710041334665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G033082P03LogY ^ 2) * q11EdgeS001G033082P03LogH2)) = q11EdgeS001G033082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082P03LogY ^ 2) 1 4 q11EdgeS001G033082P03LogH2 q11EdgeS001G033082P03LogH1 q11EdgeS001G033082P03LogH2_exact hBridge32
theorem q11EdgeS001G033082P03LogH0_exact : hsum (q11EdgeS001G033082P03LogY ^ 2) 0 6 = q11EdgeS001G033082P03LogH0 := by
  have hBridge1 : q11EdgeS001G033082P03LogY = N3.frac (-115293357887) (984218269889) := rfl
  have hInt2 : (984218269889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984218269889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (968685602783296444072321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115293357887 : Int) * (-115293357887 : Int) * (968685602783296444072321 : Int) = (13292558372859865104769 : Int) * 984218269889 * 984218269889 := rfl
  have hBridge6 : (q11EdgeS001G033082P03LogY * q11EdgeS001G033082P03LogY) = N3.frac (13292558372859865104769) (968685602783296444072321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P03LogY ^ 2) = (q11EdgeS001G033082P03LogY * q11EdgeS001G033082P03LogY) := pow_two q11EdgeS001G033082P03LogY
  have hBridge8 : (q11EdgeS001G033082P03LogY ^ 2) = N3.frac (13292558372859865104769) (968685602783296444072321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P03LogH0 = N3.frac (2969038832007726798092435467789815709798967857682646720941611235530718859328309056738567689156943861049528560410529143898988) (2955408132688423929142680133903038492456167047123383933167663554855044179358723079590759724710811715734414968992330624307465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082P03LogH1 = N3.frac (1025438364606575999088548399255777353148840046626121591516655841879125484610666114075358685269188067) (3050946689201052289860787214103051476916199879261578717969613331545409428147906387740173710041334665) := rfl
  have hInt19 : (968685602783296444072321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3050946689201052289860787214103051476916199879261578717969613331545409428147906387740173710041334665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2955408132688423929142680133903038492456167047123383933167663554855044179358723079590759724710811715734414968992330624307465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13292558372859865104769 : Int) * (1025438364606575999088548399255777353148840046626121591516655841879125484610666114075358685269188067 : Int) * (2955408132688423929142680133903038492456167047123383933167663554855044179358723079590759724710811715734414968992330624307465 : Int) = (13630699319302868949755333886777217342800810559262787773947680675674679969585977147807964446132145315113591418198519591523 : Int) * 968685602783296444072321 * 3050946689201052289860787214103051476916199879261578717969613331545409428147906387740173710041334665 := rfl
  have hBridge23 : ((q11EdgeS001G033082P03LogY ^ 2) * q11EdgeS001G033082P03LogH1) = N3.frac (13630699319302868949755333886777217342800810559262787773947680675674679969585977147807964446132145315113591418198519591523) (2955408132688423929142680133903038492456167047123383933167663554855044179358723079590759724710811715734414968992330624307465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2955408132688423929142680133903038492456167047123383933167663554855044179358723079590759724710811715734414968992330624307465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2955408132688423929142680133903038492456167047123383933167663554855044179358723079590759724710811715734414968992330624307465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2955408132688423929142680133903038492456167047123383933167663554855044179358723079590759724710811715734414968992330624307465 + (13630699319302868949755333886777217342800810559262787773947680675674679969585977147807964446132145315113591418198519591523 : Int) * 1) * (2955408132688423929142680133903038492456167047123383933167663554855044179358723079590759724710811715734414968992330624307465 : Int) = (2969038832007726798092435467789815709798967857682646720941611235530718859328309056738567689156943861049528560410529143898988 : Int) * 1 * 2955408132688423929142680133903038492456167047123383933167663554855044179358723079590759724710811715734414968992330624307465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G033082P03LogY ^ 2) * q11EdgeS001G033082P03LogH1)) = N3.frac (2969038832007726798092435467789815709798967857682646720941611235530718859328309056738567689156943861049528560410529143898988) (2955408132688423929142680133903038492456167047123383933167663554855044179358723079590759724710811715734414968992330624307465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2955408132688423929142680133903038492456167047123383933167663554855044179358723079590759724710811715734414968992330624307465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2955408132688423929142680133903038492456167047123383933167663554855044179358723079590759724710811715734414968992330624307465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2969038832007726798092435467789815709798967857682646720941611235530718859328309056738567689156943861049528560410529143898988 : Int) * 2955408132688423929142680133903038492456167047123383933167663554855044179358723079590759724710811715734414968992330624307465 = (2969038832007726798092435467789815709798967857682646720941611235530718859328309056738567689156943861049528560410529143898988 : Int) * 2955408132688423929142680133903038492456167047123383933167663554855044179358723079590759724710811715734414968992330624307465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G033082P03LogY ^ 2) * q11EdgeS001G033082P03LogH1)) = q11EdgeS001G033082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082P03LogY ^ 2) 0 5 q11EdgeS001G033082P03LogH1 q11EdgeS001G033082P03LogH0 q11EdgeS001G033082P03LogH1_exact hBridge32
theorem q11EdgeS001G033082P03LogP0_exact : (q11EdgeS001G033082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G033082P03LogP0 := by
  have hBridge1 : q11EdgeS001G033082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G033082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G033082P03LogP1_exact : (q11EdgeS001G033082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G033082P03LogP1 := by
  have hBridge1 : q11EdgeS001G033082P03LogP1 = N3.frac (13292558372859865104769) (968685602783296444072321) := rfl
  have hBridge2 : q11EdgeS001G033082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G033082P03LogY = N3.frac (-115293357887) (984218269889) := rfl
  have hInt4 : (984218269889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984218269889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (968685602783296444072321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115293357887 : Int) * (-115293357887 : Int) * (968685602783296444072321 : Int) = (13292558372859865104769 : Int) * 984218269889 * 984218269889 := rfl
  have hBridge8 : (q11EdgeS001G033082P03LogY * q11EdgeS001G033082P03LogY) = N3.frac (13292558372859865104769) (968685602783296444072321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P03LogY ^ 2) = (q11EdgeS001G033082P03LogY * q11EdgeS001G033082P03LogY) := pow_two q11EdgeS001G033082P03LogY
  have hBridge10 : (q11EdgeS001G033082P03LogY ^ 2) = N3.frac (13292558372859865104769) (968685602783296444072321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (968685602783296444072321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (968685602783296444072321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (13292558372859865104769 : Int) * (968685602783296444072321 : Int) = (13292558372859865104769 : Int) * 1 * 968685602783296444072321 := rfl
  have hBridge15 : (q11EdgeS001G033082P03LogP0 * (q11EdgeS001G033082P03LogY ^ 2)) = N3.frac (13292558372859865104769) (968685602783296444072321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (968685602783296444072321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (968685602783296444072321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13292558372859865104769 : Int) * 968685602783296444072321 = (13292558372859865104769 : Int) * 968685602783296444072321 := rfl
  have hBridge19 : (q11EdgeS001G033082P03LogP0 * (q11EdgeS001G033082P03LogY ^ 2)) = q11EdgeS001G033082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P03LogY ^ 2) 0 q11EdgeS001G033082P03LogP0 q11EdgeS001G033082P03LogP1 q11EdgeS001G033082P03LogP0_exact hBridge19
theorem q11EdgeS001G033082P03LogP2_exact : (q11EdgeS001G033082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G033082P03LogP2 := by
  have hBridge1 : q11EdgeS001G033082P03LogP2 = N3.frac (176692108095886904579115024150535403346543361) (938351797039638379554864518140826700258278327041) := rfl
  have hBridge2 : q11EdgeS001G033082P03LogP1 = N3.frac (13292558372859865104769) (968685602783296444072321) := rfl
  have hBridge3 : q11EdgeS001G033082P03LogY = N3.frac (-115293357887) (984218269889) := rfl
  have hInt4 : (984218269889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984218269889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (968685602783296444072321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115293357887 : Int) * (-115293357887 : Int) * (968685602783296444072321 : Int) = (13292558372859865104769 : Int) * 984218269889 * 984218269889 := rfl
  have hBridge8 : (q11EdgeS001G033082P03LogY * q11EdgeS001G033082P03LogY) = N3.frac (13292558372859865104769) (968685602783296444072321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P03LogY ^ 2) = (q11EdgeS001G033082P03LogY * q11EdgeS001G033082P03LogY) := pow_two q11EdgeS001G033082P03LogY
  have hBridge10 : (q11EdgeS001G033082P03LogY ^ 2) = N3.frac (13292558372859865104769) (968685602783296444072321) := hBridge9.trans hBridge8
  have hInt11 : (968685602783296444072321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (968685602783296444072321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (938351797039638379554864518140826700258278327041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13292558372859865104769 : Int) * (13292558372859865104769 : Int) * (938351797039638379554864518140826700258278327041 : Int) = (176692108095886904579115024150535403346543361 : Int) * 968685602783296444072321 * 968685602783296444072321 := rfl
  have hBridge15 : (q11EdgeS001G033082P03LogP1 * (q11EdgeS001G033082P03LogY ^ 2)) = N3.frac (176692108095886904579115024150535403346543361) (938351797039638379554864518140826700258278327041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (938351797039638379554864518140826700258278327041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (938351797039638379554864518140826700258278327041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (176692108095886904579115024150535403346543361 : Int) * 938351797039638379554864518140826700258278327041 = (176692108095886904579115024150535403346543361 : Int) * 938351797039638379554864518140826700258278327041 := rfl
  have hBridge19 : (q11EdgeS001G033082P03LogP1 * (q11EdgeS001G033082P03LogY ^ 2)) = q11EdgeS001G033082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P03LogY ^ 2) 1 q11EdgeS001G033082P03LogP1 q11EdgeS001G033082P03LogP2 q11EdgeS001G033082P03LogP1_exact hBridge19
theorem q11EdgeS001G033082P03LogP3_exact : (q11EdgeS001G033082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G033082P03LogP3 := by
  have hBridge1 : q11EdgeS001G033082P03LogP3 = N3.frac (2348690160888241830268005816927077410126993860347587472320266388609) (908967876138131547471429437848638000126634299062289986604863289093932161) := rfl
  have hBridge2 : q11EdgeS001G033082P03LogP2 = N3.frac (176692108095886904579115024150535403346543361) (938351797039638379554864518140826700258278327041) := rfl
  have hBridge3 : q11EdgeS001G033082P03LogY = N3.frac (-115293357887) (984218269889) := rfl
  have hInt4 : (984218269889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984218269889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (968685602783296444072321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115293357887 : Int) * (-115293357887 : Int) * (968685602783296444072321 : Int) = (13292558372859865104769 : Int) * 984218269889 * 984218269889 := rfl
  have hBridge8 : (q11EdgeS001G033082P03LogY * q11EdgeS001G033082P03LogY) = N3.frac (13292558372859865104769) (968685602783296444072321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P03LogY ^ 2) = (q11EdgeS001G033082P03LogY * q11EdgeS001G033082P03LogY) := pow_two q11EdgeS001G033082P03LogY
  have hBridge10 : (q11EdgeS001G033082P03LogY ^ 2) = N3.frac (13292558372859865104769) (968685602783296444072321) := hBridge9.trans hBridge8
  have hInt11 : (938351797039638379554864518140826700258278327041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (968685602783296444072321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (908967876138131547471429437848638000126634299062289986604863289093932161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (176692108095886904579115024150535403346543361 : Int) * (13292558372859865104769 : Int) * (908967876138131547471429437848638000126634299062289986604863289093932161 : Int) = (2348690160888241830268005816927077410126993860347587472320266388609 : Int) * 938351797039638379554864518140826700258278327041 * 968685602783296444072321 := rfl
  have hBridge15 : (q11EdgeS001G033082P03LogP2 * (q11EdgeS001G033082P03LogY ^ 2)) = N3.frac (2348690160888241830268005816927077410126993860347587472320266388609) (908967876138131547471429437848638000126634299062289986604863289093932161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (908967876138131547471429437848638000126634299062289986604863289093932161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (908967876138131547471429437848638000126634299062289986604863289093932161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2348690160888241830268005816927077410126993860347587472320266388609 : Int) * 908967876138131547471429437848638000126634299062289986604863289093932161 = (2348690160888241830268005816927077410126993860347587472320266388609 : Int) * 908967876138131547471429437848638000126634299062289986604863289093932161 := rfl
  have hBridge19 : (q11EdgeS001G033082P03LogP2 * (q11EdgeS001G033082P03LogY ^ 2)) = q11EdgeS001G033082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P03LogY ^ 2) 2 q11EdgeS001G033082P03LogP2 q11EdgeS001G033082P03LogP3 q11EdgeS001G033082P03LogP2_exact hBridge19
theorem q11EdgeS001G033082P03LogP4_exact : (q11EdgeS001G033082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G033082P03LogP4 := by
  have hBridge1 : q11EdgeS001G033082P03LogP4 = N3.frac (31220101063368582608551671253022329278596352672447743442515873305817826130311267053176321) (880504095007518698372521562511703167941183226338117956123986531470536631500117283619097751815681) := rfl
  have hBridge2 : q11EdgeS001G033082P03LogP3 = N3.frac (2348690160888241830268005816927077410126993860347587472320266388609) (908967876138131547471429437848638000126634299062289986604863289093932161) := rfl
  have hBridge3 : q11EdgeS001G033082P03LogY = N3.frac (-115293357887) (984218269889) := rfl
  have hInt4 : (984218269889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984218269889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (968685602783296444072321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115293357887 : Int) * (-115293357887 : Int) * (968685602783296444072321 : Int) = (13292558372859865104769 : Int) * 984218269889 * 984218269889 := rfl
  have hBridge8 : (q11EdgeS001G033082P03LogY * q11EdgeS001G033082P03LogY) = N3.frac (13292558372859865104769) (968685602783296444072321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P03LogY ^ 2) = (q11EdgeS001G033082P03LogY * q11EdgeS001G033082P03LogY) := pow_two q11EdgeS001G033082P03LogY
  have hBridge10 : (q11EdgeS001G033082P03LogY ^ 2) = N3.frac (13292558372859865104769) (968685602783296444072321) := hBridge9.trans hBridge8
  have hInt11 : (908967876138131547471429437848638000126634299062289986604863289093932161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (968685602783296444072321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (880504095007518698372521562511703167941183226338117956123986531470536631500117283619097751815681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2348690160888241830268005816927077410126993860347587472320266388609 : Int) * (13292558372859865104769 : Int) * (880504095007518698372521562511703167941183226338117956123986531470536631500117283619097751815681 : Int) = (31220101063368582608551671253022329278596352672447743442515873305817826130311267053176321 : Int) * 908967876138131547471429437848638000126634299062289986604863289093932161 * 968685602783296444072321 := rfl
  have hBridge15 : (q11EdgeS001G033082P03LogP3 * (q11EdgeS001G033082P03LogY ^ 2)) = N3.frac (31220101063368582608551671253022329278596352672447743442515873305817826130311267053176321) (880504095007518698372521562511703167941183226338117956123986531470536631500117283619097751815681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (880504095007518698372521562511703167941183226338117956123986531470536631500117283619097751815681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (880504095007518698372521562511703167941183226338117956123986531470536631500117283619097751815681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31220101063368582608551671253022329278596352672447743442515873305817826130311267053176321 : Int) * 880504095007518698372521562511703167941183226338117956123986531470536631500117283619097751815681 = (31220101063368582608551671253022329278596352672447743442515873305817826130311267053176321 : Int) * 880504095007518698372521562511703167941183226338117956123986531470536631500117283619097751815681 := rfl
  have hBridge19 : (q11EdgeS001G033082P03LogP3 * (q11EdgeS001G033082P03LogY ^ 2)) = q11EdgeS001G033082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P03LogY ^ 2) 3 q11EdgeS001G033082P03LogP3 q11EdgeS001G033082P03LogP4 q11EdgeS001G033082P03LogP3_exact hBridge19
theorem q11EdgeS001G033082P03LogP5_exact : (q11EdgeS001G033082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G033082P03LogP5 := by
  have hBridge1 : q11EdgeS001G033082P03LogP5 = N3.frac (414995015791411230746829311101719007472476758797846494809278024509016605164361971276394598391970007150894974849) (852931640025519171469748956393373302296152105951914555026742728673894424057351538121431377982918244079196239247425865601) := rfl
  have hBridge2 : q11EdgeS001G033082P03LogP4 = N3.frac (31220101063368582608551671253022329278596352672447743442515873305817826130311267053176321) (880504095007518698372521562511703167941183226338117956123986531470536631500117283619097751815681) := rfl
  have hBridge3 : q11EdgeS001G033082P03LogY = N3.frac (-115293357887) (984218269889) := rfl
  have hInt4 : (984218269889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984218269889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (968685602783296444072321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115293357887 : Int) * (-115293357887 : Int) * (968685602783296444072321 : Int) = (13292558372859865104769 : Int) * 984218269889 * 984218269889 := rfl
  have hBridge8 : (q11EdgeS001G033082P03LogY * q11EdgeS001G033082P03LogY) = N3.frac (13292558372859865104769) (968685602783296444072321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P03LogY ^ 2) = (q11EdgeS001G033082P03LogY * q11EdgeS001G033082P03LogY) := pow_two q11EdgeS001G033082P03LogY
  have hBridge10 : (q11EdgeS001G033082P03LogY ^ 2) = N3.frac (13292558372859865104769) (968685602783296444072321) := hBridge9.trans hBridge8
  have hInt11 : (880504095007518698372521562511703167941183226338117956123986531470536631500117283619097751815681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (968685602783296444072321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (852931640025519171469748956393373302296152105951914555026742728673894424057351538121431377982918244079196239247425865601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31220101063368582608551671253022329278596352672447743442515873305817826130311267053176321 : Int) * (13292558372859865104769 : Int) * (852931640025519171469748956393373302296152105951914555026742728673894424057351538121431377982918244079196239247425865601 : Int) = (414995015791411230746829311101719007472476758797846494809278024509016605164361971276394598391970007150894974849 : Int) * 880504095007518698372521562511703167941183226338117956123986531470536631500117283619097751815681 * 968685602783296444072321 := rfl
  have hBridge15 : (q11EdgeS001G033082P03LogP4 * (q11EdgeS001G033082P03LogY ^ 2)) = N3.frac (414995015791411230746829311101719007472476758797846494809278024509016605164361971276394598391970007150894974849) (852931640025519171469748956393373302296152105951914555026742728673894424057351538121431377982918244079196239247425865601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (852931640025519171469748956393373302296152105951914555026742728673894424057351538121431377982918244079196239247425865601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (852931640025519171469748956393373302296152105951914555026742728673894424057351538121431377982918244079196239247425865601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (414995015791411230746829311101719007472476758797846494809278024509016605164361971276394598391970007150894974849 : Int) * 852931640025519171469748956393373302296152105951914555026742728673894424057351538121431377982918244079196239247425865601 = (414995015791411230746829311101719007472476758797846494809278024509016605164361971276394598391970007150894974849 : Int) * 852931640025519171469748956393373302296152105951914555026742728673894424057351538121431377982918244079196239247425865601 := rfl
  have hBridge19 : (q11EdgeS001G033082P03LogP4 * (q11EdgeS001G033082P03LogY ^ 2)) = q11EdgeS001G033082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P03LogY ^ 2) 4 q11EdgeS001G033082P03LogP4 q11EdgeS001G033082P03LogP5 q11EdgeS001G033082P03LogP4_exact hBridge19
theorem q11EdgeS001G033082P03LogP6_exact : (q11EdgeS001G033082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G033082P03LogP6 := by
  have hBridge1 : q11EdgeS001G033082P03LogP6 = N3.frac (5516345471853235293690684399116633156074841208910059002235550966713709127682253070313277357727375066129425834348914372568651004954881) (826222599851065654646477098017152749260980172166036263859248328623432398659646256106760933993772064135158936708589850480809244699498308870129921) := rfl
  have hBridge2 : q11EdgeS001G033082P03LogP5 = N3.frac (414995015791411230746829311101719007472476758797846494809278024509016605164361971276394598391970007150894974849) (852931640025519171469748956393373302296152105951914555026742728673894424057351538121431377982918244079196239247425865601) := rfl
  have hBridge3 : q11EdgeS001G033082P03LogY = N3.frac (-115293357887) (984218269889) := rfl
  have hInt4 : (984218269889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984218269889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (968685602783296444072321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115293357887 : Int) * (-115293357887 : Int) * (968685602783296444072321 : Int) = (13292558372859865104769 : Int) * 984218269889 * 984218269889 := rfl
  have hBridge8 : (q11EdgeS001G033082P03LogY * q11EdgeS001G033082P03LogY) = N3.frac (13292558372859865104769) (968685602783296444072321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P03LogY ^ 2) = (q11EdgeS001G033082P03LogY * q11EdgeS001G033082P03LogY) := pow_two q11EdgeS001G033082P03LogY
  have hBridge10 : (q11EdgeS001G033082P03LogY ^ 2) = N3.frac (13292558372859865104769) (968685602783296444072321) := hBridge9.trans hBridge8
  have hInt11 : (852931640025519171469748956393373302296152105951914555026742728673894424057351538121431377982918244079196239247425865601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (968685602783296444072321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (826222599851065654646477098017152749260980172166036263859248328623432398659646256106760933993772064135158936708589850480809244699498308870129921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (414995015791411230746829311101719007472476758797846494809278024509016605164361971276394598391970007150894974849 : Int) * (13292558372859865104769 : Int) * (826222599851065654646477098017152749260980172166036263859248328623432398659646256106760933993772064135158936708589850480809244699498308870129921 : Int) = (5516345471853235293690684399116633156074841208910059002235550966713709127682253070313277357727375066129425834348914372568651004954881 : Int) * 852931640025519171469748956393373302296152105951914555026742728673894424057351538121431377982918244079196239247425865601 * 968685602783296444072321 := rfl
  have hBridge15 : (q11EdgeS001G033082P03LogP5 * (q11EdgeS001G033082P03LogY ^ 2)) = N3.frac (5516345471853235293690684399116633156074841208910059002235550966713709127682253070313277357727375066129425834348914372568651004954881) (826222599851065654646477098017152749260980172166036263859248328623432398659646256106760933993772064135158936708589850480809244699498308870129921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (826222599851065654646477098017152749260980172166036263859248328623432398659646256106760933993772064135158936708589850480809244699498308870129921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (826222599851065654646477098017152749260980172166036263859248328623432398659646256106760933993772064135158936708589850480809244699498308870129921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5516345471853235293690684399116633156074841208910059002235550966713709127682253070313277357727375066129425834348914372568651004954881 : Int) * 826222599851065654646477098017152749260980172166036263859248328623432398659646256106760933993772064135158936708589850480809244699498308870129921 = (5516345471853235293690684399116633156074841208910059002235550966713709127682253070313277357727375066129425834348914372568651004954881 : Int) * 826222599851065654646477098017152749260980172166036263859248328623432398659646256106760933993772064135158936708589850480809244699498308870129921 := rfl
  have hBridge19 : (q11EdgeS001G033082P03LogP5 * (q11EdgeS001G033082P03LogY ^ 2)) = q11EdgeS001G033082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P03LogY ^ 2) 5 q11EdgeS001G033082P03LogP5 q11EdgeS001G033082P03LogP6 q11EdgeS001G033082P03LogP5_exact hBridge19
def q11EdgeS001G033082P03LogPositive : QI := ⟨((1265460576727 : Rat) / 1099511627776), ((1265460576733 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G033082P03LogPositive_exact : logPos q11EdgeS001G033082P03LogArgument q11EdgeS001G033082P03LogK = q11EdgeS001G033082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G033082P03LogArgument q11EdgeS001G033082P03LogK q11EdgeS001G033082P03LogDown q11EdgeS001G033082P03LogUp q11EdgeS001G033082P03LogY q11EdgeS001G033082P03LogH0 q11EdgeS001G033082P03LogP6 q11EdgeS001G033082P03LogPositive
    q11EdgeS001G033082P03LogDown_exact q11EdgeS001G033082P03LogUp_exact q11EdgeS001G033082P03LogY_exact q11EdgeS001G033082P03LogH0_exact q11EdgeS001G033082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P03LogDown = N3.frac (434462456001) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G033082P03LogUp = N3.frac (868924912003) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G033082P03LogY = N3.frac (-115293357887) (984218269889) := rfl
  have hBridge7 : q11EdgeS001G033082P03LogH0 = N3.frac (2969038832007726798092435467789815709798967857682646720941611235530718859328309056738567689156943861049528560410529143898988) (2955408132688423929142680133903038492456167047123383933167663554855044179358723079590759724710811715734414968992330624307465) := rfl
  have hBridge8 : q11EdgeS001G033082P03LogP6 = N3.frac (5516345471853235293690684399116633156074841208910059002235550966713709127682253070313277357727375066129425834348914372568651004954881) (826222599851065654646477098017152749260980172166036263859248328623432398659646256106760933993772064135158936708589850480809244699498308870129921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (434462456001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434462456000 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G033082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (984218269889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 984218269888 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-115293357887 : Int) * 1 < (0 : Int) * 984218269889 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 115293357886 rfl
  have hBridge16 : q11EdgeS001G033082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G033082P03LogY) = N3.frac (115293357887) (984218269889) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-115293357887) (984218269889))
  have hInt18 : (984218269889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2955408132688423929142680133903038492456167047123383933167663554855044179358723079590759724710811715734414968992330624307465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2908766679170480745838996168418579397925379509288150869017377827319871028393102234895071582405977027712957579797215228765764451087421385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-115293357887 : Int) * (2969038832007726798092435467789815709798967857682646720941611235530718859328309056738567689156943861049528560410529143898988 : Int) * (2908766679170480745838996168418579397925379509288150869017377827319871028393102234895071582405977027712957579797215228765764451087421385 : Int) = (-342310456639067316481791751295343483523627334039015070866908201808463419830919144509103073581746097883150895748039036230589746061118356 : Int) * 984218269889 * 2955408132688423929142680133903038492456167047123383933167663554855044179358723079590759724710811715734414968992330624307465 := rfl
  have hBridge22 : (q11EdgeS001G033082P03LogY * q11EdgeS001G033082P03LogH0) = N3.frac (-342310456639067316481791751295343483523627334039015070866908201808463419830919144509103073581746097883150895748039036230589746061118356) (2908766679170480745838996168418579397925379509288150869017377827319871028393102234895071582405977027712957579797215228765764451087421385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2908766679170480745838996168418579397925379509288150869017377827319871028393102234895071582405977027712957579797215228765764451087421385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2908766679170480745838996168418579397925379509288150869017377827319871028393102234895071582405977027712957579797215228765764451087421385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-342310456639067316481791751295343483523627334039015070866908201808463419830919144509103073581746097883150895748039036230589746061118356 : Int) * (2908766679170480745838996168418579397925379509288150869017377827319871028393102234895071582405977027712957579797215228765764451087421385 : Int) = (-684620913278134632963583502590686967047254668078030141733816403616926839661838289018206147163492195766301791496078072461179492122236712 : Int) * 1 * 2908766679170480745838996168418579397925379509288150869017377827319871028393102234895071582405977027712957579797215228765764451087421385 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G033082P03LogY * q11EdgeS001G033082P03LogH0)) = N3.frac (-684620913278134632963583502590686967047254668078030141733816403616926839661838289018206147163492195766301791496078072461179492122236712) (2908766679170480745838996168418579397925379509288150869017377827319871028393102234895071582405977027712957579797215228765764451087421385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (984218269889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (826222599851065654646477098017152749260980172166036263859248328623432398659646256106760933993772064135158936708589850480809244699498308870129921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (813183377768607387689104863339303551323481728385589565262382888209769552393546360746152447331084068064126475743365154805127269614777069262440613237272248769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (115293357887 : Int) * (5516345471853235293690684399116633156074841208910059002235550966713709127682253070313277357727375066129425834348914372568651004954881 : Int) * (813183377768607387689104863339303551323481728385589565262382888209769552393546360746152447331084068064126475743365154805127269614777069262440613237272248769 : Int) = (635997992714706941854299629505321533117826995655563165739029510679952490727088582054133261612355978476340184581412962386475535791065305420496447 : Int) * 984218269889 * 826222599851065654646477098017152749260980172166036263859248328623432398659646256106760933993772064135158936708589850480809244699498308870129921 := rfl
  have hBridge32 : ((-q11EdgeS001G033082P03LogY) * q11EdgeS001G033082P03LogP6) = N3.frac (635997992714706941854299629505321533117826995655563165739029510679952490727088582054133261612355978476340184581412962386475535791065305420496447) (813183377768607387689104863339303551323481728385589565262382888209769552393546360746152447331084068064126475743365154805127269614777069262440613237272248769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (984218269889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (984218269889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (968685602783296444072321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-115293357887 : Int) * (-115293357887 : Int) * (968685602783296444072321 : Int) = (13292558372859865104769 : Int) * 984218269889 * 984218269889 := rfl
  have hBridge37 : (q11EdgeS001G033082P03LogY * q11EdgeS001G033082P03LogY) = N3.frac (13292558372859865104769) (968685602783296444072321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G033082P03LogY ^ 2) = (q11EdgeS001G033082P03LogY * q11EdgeS001G033082P03LogY) := pow_two q11EdgeS001G033082P03LogY
  have hBridge39 : (q11EdgeS001G033082P03LogY ^ 2) = N3.frac (13292558372859865104769) (968685602783296444072321) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (968685602783296444072321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (968685602783296444072321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 968685602783296444072321 - (13292558372859865104769 : Int) * 1) * (968685602783296444072321 : Int) = (955393044410436578967552 : Int) * 1 * 968685602783296444072321 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G033082P03LogY ^ 2)) = N3.frac (955393044410436578967552) (968685602783296444072321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (813183377768607387689104863339303551323481728385589565262382888209769552393546360746152447331084068064126475743365154805127269614777069262440613237272248769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (968685602783296444072321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (802024661787105696832337055454997272744144714194966560071227285696746225426159047813450803195102874235412819078360669715018339562327082541699416531589398528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (955393044410436578967552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (635997992714706941854299629505321533117826995655563165739029510679952490727088582054133261612355978476340184581412962386475535791065305420496447 : Int) * 968685602783296444072321 * (802024661787105696832337055454997272744144714194966560071227285696746225426159047813450803195102874235412819078360669715018339562327082541699416531589398528 : Int) = (635997992714706941854299629505321533117826995655563165739029510679952490727088582054133261612355978476340184581412962386475535791065305420496447 : Int) * 813183377768607387689104863339303551323481728385589565262382888209769552393546360746152447331084068064126475743365154805127269614777069262440613237272248769 * (955393044410436578967552 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G033082P03LogY) * q11EdgeS001G033082P03LogP6) / ((1 : Rat) - (q11EdgeS001G033082P03LogY ^ 2))) = N3.frac (635997992714706941854299629505321533117826995655563165739029510679952490727088582054133261612355978476340184581412962386475535791065305420496447) (802024661787105696832337055454997272744144714194966560071227285696746225426159047813450803195102874235412819078360669715018339562327082541699416531589398528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (802024661787105696832337055454997272744144714194966560071227285696746225426159047813450803195102874235412819078360669715018339562327082541699416531589398528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (401012330893552848416168527727498636372072357097483280035613642848373112713079523906725401597551437117706409539180334857509169781163541270849708265794699264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (635997992714706941854299629505321533117826995655563165739029510679952490727088582054133261612355978476340184581412962386475535791065305420496447 : Int) * (401012330893552848416168527727498636372072357097483280035613642848373112713079523906725401597551437117706409539180334857509169781163541270849708265794699264 : Int) = (635997992714706941854299629505321533117826995655563165739029510679952490727088582054133261612355978476340184581412962386475535791065305420496447 : Int) * 1 * 802024661787105696832337055454997272744144714194966560071227285696746225426159047813450803195102874235412819078360669715018339562327082541699416531589398528 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G033082P03LogY) * q11EdgeS001G033082P03LogP6) / ((1 : Rat) - (q11EdgeS001G033082P03LogY ^ 2)))) = N3.frac (635997992714706941854299629505321533117826995655563165739029510679952490727088582054133261612355978476340184581412962386475535791065305420496447) (401012330893552848416168527727498636372072357097483280035613642848373112713079523906725401597551437117706409539180334857509169781163541270849708265794699264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G033082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G033082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G033082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G033082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((868924912003 : Int) * 549755813888 - (434462456001 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G033082P03LogUp - q11EdgeS001G033082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (868924912002 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (434462456001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (868924912002 : Int) = (1 : Int) * 1099511627776 * (434462456001 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G033082P03LogUp - q11EdgeS001G033082P03LogDown) / q11EdgeS001G033082P03LogDown) = N3.frac (1) (868924912002) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2908766679170480745838996168418579397925379509288150869017377827319871028393102234895071582405977027712957579797215228765764451087421385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (401012330893552848416168527727498636372072357097483280035613642848373112713079523906725401597551437117706409539180334857509169781163541270849708265794699264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (9452433513919459998381115296433896428770276988726391600839464438568794799665445920658527323370855303488793939137822178784144716270283472812885980550875054080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-684620913278134632963583502590686967047254668078030141733816403616926839661838289018206147163492195766301791496078072461179492122236712 : Int) * 401012330893552848416168527727498636372072357097483280035613642848373112713079523906725401597551437117706409539180334857509169781163541270849708265794699264 - (635997992714706941854299629505321533117826995655563165739029510679952490727088582054133261612355978476340184581412962386475535791065305420496447 : Int) * 2908766679170480745838996168418579397925379509288150869017377827319871028393102234895071582405977027712957579797215228765764451087421385) * (9452433513919459998381115296433896428770276988726391600839464438568794799665445920658527323370855303488793939137822178784144716270283472812885980550875054080 : Int) = (-2224768906830809514469157747130250121580384509950624878624806875134682411749903021228295402497191799465565121058811487090083857434666352332147429617925005261 : Int) * 2908766679170480745838996168418579397925379509288150869017377827319871028393102234895071582405977027712957579797215228765764451087421385 * 401012330893552848416168527727498636372072357097483280035613642848373112713079523906725401597551437117706409539180334857509169781163541270849708265794699264 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G033082P03LogY * q11EdgeS001G033082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G033082P03LogY) * q11EdgeS001G033082P03LogP6) / ((1 : Rat) - (q11EdgeS001G033082P03LogY ^ 2))))) = N3.frac (-2224768906830809514469157747130250121580384509950624878624806875134682411749903021228295402497191799465565121058811487090083857434666352332147429617925005261) (9452433513919459998381115296433896428770276988726391600839464438568794799665445920658527323370855303488793939137822178784144716270283472812885980550875054080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G033082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (9452433513919459998381115296433896428770276988726391600839464438568794799665445920658527323370855303488793939137822178784144716270283472812885980550875054080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (901454306976266860807525186198606150509860705254210624774881786209945182768387405458309871995053797100905794061453073385633918406513545304573629431808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2224768906830809514469157747130250121580384509950624878624806875134682411749903021228295402497191799465565121058811487090083857434666352332147429617925005261 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 9452433513919459998381115296433896428770276988726391600839464438568794799665445920658527323370855303488793939137822178784144716270283472812885980550875054080) * (901454306976266860807525186198606150509860705254210624774881786209945182768387405458309871995053797100905794061453073385633918406513545304573629431808000000000000000000000 : Int) = (1037510525930062388698835061001579709811253723158642146997518794331143573286207058996632175450378429899780561129958246777215178715539347995844731074890925476398595937143747 : Int) * 9452433513919459998381115296433896428770276988726391600839464438568794799665445920658527323370855303488793939137822178784144716270283472812885980550875054080 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G033082P03LogY * q11EdgeS001G033082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G033082P03LogY) * q11EdgeS001G033082P03LogP6) / ((1 : Rat) - (q11EdgeS001G033082P03LogY ^ 2))))) + ((q11EdgeS001G033082P03LogK : Rat) * L2.lo)) = N3.frac (1037510525930062388698835061001579709811253723158642146997518794331143573286207058996632175450378429899780561129958246777215178715539347995844731074890925476398595937143747) (901454306976266860807525186198606150509860705254210624774881786209945182768387405458309871995053797100905794061453073385633918406513545304573629431808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2908766679170480745838996168418579397925379509288150869017377827319871028393102234895071582405977027712957579797215228765764451087421385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (401012330893552848416168527727498636372072357097483280035613642848373112713079523906725401597551437117706409539180334857509169781163541270849708265794699264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (66167034597436219988667807075037275001391938921084741205876251069981563597658121444609691263595987124421557573964755251489013013891984309690201863856125378560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-684620913278134632963583502590686967047254668078030141733816403616926839661838289018206147163492195766301791496078072461179492122236712 : Int) * 401012330893552848416168527727498636372072357097483280035613642848373112713079523906725401597551437117706409539180334857509169781163541270849708265794699264 + (635997992714706941854299629505321533117826995655563165739029510679952490727088582054133261612355978476340184581412962386475535791065305420496447 : Int) * 2908766679170480745838996168418579397925379509288150869017377827319871028393102234895071582405977027712957579797215228765764451087421385) * (66167034597436219988667807075037275001391938921084741205876251069981563597658121444609691263595987124421557573964755251489013013891984309690201863856125378560 : Int) = (-15573382347605787263688250939099831973325935463725491241807312281248897143724936826658128585402478619926878374514488148718720724455127539513980456536711209317 : Int) * 2908766679170480745838996168418579397925379509288150869017377827319871028393102234895071582405977027712957579797215228765764451087421385 * 401012330893552848416168527727498636372072357097483280035613642848373112713079523906725401597551437117706409539180334857509169781163541270849708265794699264 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G033082P03LogY * q11EdgeS001G033082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G033082P03LogY) * q11EdgeS001G033082P03LogP6) / ((1 : Rat) - (q11EdgeS001G033082P03LogY ^ 2))))) = N3.frac (-15573382347605787263688250939099831973325935463725491241807312281248897143724936826658128585402478619926878374514488148718720724455127539513980456536711209317) (66167034597436219988667807075037275001391938921084741205876251069981563597658121444609691263595987124421557573964755251489013013891984309690201863856125378560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (66167034597436219988667807075037275001391938921084741205876251069981563597658121444609691263595987124421557573964755251489013013891984309690201863856125378560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (868924912002 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (66167034597436219988667807075037275001391938921084741205876251069981563597658121444609691263595987124421557573964755251489013013891984309690201863856125378560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-15573382347605787263688250939099831973325935463725491241807312281248897143724936826658128585402478619926878374514488148718720724455127539513980456536711209317 : Int) * 868924912002 + (1 : Int) * 66167034597436219988667807075037275001391938921084741205876251069981563597658121444609691263595987124421557573964755251489013013891984309690201863856125378560) * (66167034597436219988667807075037275001391938921084741205876251069981563597658121444609691263595987124421557573964755251489013013891984309690201863856125378560 : Int) = (-15573382347529639102111219385807786706279370242831814287958741546176936047045230120994821848452481866018991804890384904646099926165316542108358413196240200037 : Int) * 66167034597436219988667807075037275001391938921084741205876251069981563597658121444609691263595987124421557573964755251489013013891984309690201863856125378560 * 868924912002 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G033082P03LogY * q11EdgeS001G033082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G033082P03LogY) * q11EdgeS001G033082P03LogP6) / ((1 : Rat) - (q11EdgeS001G033082P03LogY ^ 2))))) + ((q11EdgeS001G033082P03LogUp - q11EdgeS001G033082P03LogDown) / q11EdgeS001G033082P03LogDown)) = N3.frac (-15573382347529639102111219385807786706279370242831814287958741546176936047045230120994821848452481866018991804890384904646099926165316542108358413196240200037) (66167034597436219988667807075037275001391938921084741205876251069981563597658121444609691263595987124421557573964755251489013013891984309690201863856125378560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G033082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (66167034597436219988667807075037275001391938921084741205876251069981563597658121444609691263595987124421557573964755251489013013891984309690201863856125378560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6310180148833868025652676303390243053569024936779474373424172503469616279378711838208169103965376579706340558430171513699437428845594817132015406022656000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-15573382347529639102111219385807786706279370242831814287958741546176936047045230120994821848452481866018991804890384904646099926165316542108358413196240200037 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 66167034597436219988667807075037275001391938921084741205876251069981563597658121444609691263595987124421557573964755251489013013891984309690201863856125378560) * (6310180148833868025652676303390243053569024936779474373424172503469616279378711838208169103965376579706340558430171513699437428845594817132015406022656000000000000000000000 : Int) = (7262573681537714428879174806407385615388280851555669667007695118668378311421098065028656930597028527152122930695246160442342092285447554607964854370875997588461856180645291 : Int) * 66167034597436219988667807075037275001391938921084741205876251069981563597658121444609691263595987124421557573964755251489013013891984309690201863856125378560 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G033082P03LogY * q11EdgeS001G033082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G033082P03LogY) * q11EdgeS001G033082P03LogP6) / ((1 : Rat) - (q11EdgeS001G033082P03LogY ^ 2))))) + ((q11EdgeS001G033082P03LogUp - q11EdgeS001G033082P03LogDown) / q11EdgeS001G033082P03LogDown)) + ((q11EdgeS001G033082P03LogK : Rat) * L2.hi)) = N3.frac (7262573681537714428879174806407385615388280851555669667007695118668378311421098065028656930597028527152122930695246160442342092285447554607964854370875997588461856180645291) (6310180148833868025652676303390243053569024936779474373424172503469616279378711838208169103965376579706340558430171513699437428845594817132015406022656000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (901454306976266860807525186198606150509860705254210624774881786209945182768387405458309871995053797100905794061453073385633918406513545304573629431808000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1265460576727 : Int) * 901454306976266860807525186198606150509860705254210624774881786209945182768387405458309871995053797100905794061453073385633918406513545304573629431808000000000000000000000 ≤ (1037510525930062388698835061001579709811253723158642146997518794331143573286207058996632175450378429899780561129958246777215178715539347995844731074890925476398595937143747 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 871992152542309488320963654247605702070758954368460867703484946339724391332710161843289203603346546100767866700014314537925506225775576694958633873712489049821444069916672 rfl
  have hInt115 : (1037510525930062388698835061001579709811253723158642146997518794331143573286207058996632175450378429899780561129958246777215178715539347995844731074890925476398595937143747 : Int) * 1099511627776 < ((1265460576727 : Int)+1) * 901454306976266860807525186198606150509860705254210624774881786209945182768387405458309871995053797100905794061453073385633918406513545304573629431808000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29462154433957372486561531951000448439101750885749757071396839870220791435677243615020668391707251000137927361438758847708412180737968609614995558095510950178555930083327 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G033082P03LogY * q11EdgeS001G033082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G033082P03LogY) * q11EdgeS001G033082P03LogP6) / ((1 : Rat) - (q11EdgeS001G033082P03LogY ^ 2))))) + ((q11EdgeS001G033082P03LogK : Rat) * L2.lo))) = N3.frac (1265460576727) 1099511627776 := root129_rdn_cert (1265460576727 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6310180148833868025652676303390243053569024936779474373424172503469616279378711838208169103965376579706340558430171513699437428845594817132015406022656000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1265460576733 : Int)-1) * 6310180148833868025652676303390243053569024936779474373424172503469616279378711838208169103965376579706340558430171513699437428845594817132015406022656000000000000000000000 < (7262573681537714428879174806407385615388280851555669667007695118668378311421098065028656930597028527152122930695246160442342092285447554607964854370875997588461856180645291 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4545201434773749013107451132981085900382298160211073134481234787465063846836934069993580682987206834537952977206086471720422538211796676981248497097354045267710213479202815 rfl
  have hInt119 : (7262573681537714428879174806407385615388280851555669667007695118668378311421098065028656930597028527152122930695246160442342092285447554607964854370875997588461856180645291 : Int) * 1099511627776 ≤ (1265460576733 : Int) * 6310180148833868025652676303390243053569024936779474373424172503469616279378711838208169103965376579706340558430171513699437428845594817132015406022656000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1764978714060119012545225170409157153186726776568401238942937716004552432541777768214588420978169745168387581224085041979014890633798140150766908925301954732289786520797184 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G033082P03LogY * q11EdgeS001G033082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G033082P03LogY) * q11EdgeS001G033082P03LogP6) / ((1 : Rat) - (q11EdgeS001G033082P03LogY ^ 2))))) + ((q11EdgeS001G033082P03LogUp - q11EdgeS001G033082P03LogDown) / q11EdgeS001G033082P03LogDown)) + ((q11EdgeS001G033082P03LogK : Rat) * L2.hi))) = N3.frac (1265460576733) 1099511627776 := root129_rup_cert (1265460576733 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G033082P03LogPositive.lo = N3.frac (1265460576727) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G033082P03LogPositive.hi = N3.frac (1265460576733) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1265460576727 : Int) * 1099511627776 = (1265460576727 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G033082P03LogY * q11EdgeS001G033082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G033082P03LogY) * q11EdgeS001G033082P03LogP6) / ((1 : Rat) - (q11EdgeS001G033082P03LogY ^ 2))))) + ((q11EdgeS001G033082P03LogK : Rat) * L2.lo))) = q11EdgeS001G033082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1265460576733 : Int) * 1099511627776 = (1265460576733 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G033082P03LogY * q11EdgeS001G033082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G033082P03LogY) * q11EdgeS001G033082P03LogP6) / ((1 : Rat) - (q11EdgeS001G033082P03LogY ^ 2))))) + ((q11EdgeS001G033082P03LogUp - q11EdgeS001G033082P03LogDown) / q11EdgeS001G033082P03LogDown)) + ((q11EdgeS001G033082P03LogK : Rat) * L2.hi))) = q11EdgeS001G033082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G033082P03LogValue : QI := ⟨((1265460576727 : Rat) / 1099511627776), ((1265460576733 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G033082P03LogValue_exact : logI q11EdgeS001G033082P03LogArgument = q11EdgeS001G033082P03LogValue := by
  refine q11LogI082_exact q11EdgeS001G033082P03LogArgument q11EdgeS001G033082P03LogK q11EdgeS001G033082P03LogPositive q11EdgeS001G033082P03LogValue q11EdgeS001G033082P03LogK_exact q11EdgeS001G033082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P03LogArgument = N3.frac (4970777026522424361982891284243831307257601) (1572468191511245046183392025607012876562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1572468191511245046183392025607012876562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1572468191511245046183392025607012876562499 rfl
  have hInt7 : (0 : Int) * 1572468191511245046183392025607012876562500 < (4970777026522424361982891284243831307257601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4970777026522424361982891284243831307257600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G033082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G033082P03LogPositive.lo = N3.frac (1265460576727) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G033082P03LogPositive.hi = N3.frac (1265460576733) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G033082P03LogValue.lo = N3.frac (1265460576727) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G033082P03LogValue.hi = N3.frac (1265460576733) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1265460576727 : Int) * 1099511627776 = (1265460576727 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G033082P03LogPositive.lo = q11EdgeS001G033082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1265460576733 : Int) * 1099511627776 = (1265460576733 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G033082P03LogPositive.hi = q11EdgeS001G033082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G033082P03AtanMagnitude : Rat := ((2223663977281569127551 : Rat) / 161541148512500000000)
def q11EdgeS001G033082P03AtanReduced : Rat := ((161541148512500000000 : Rat) / 2223663977281569127551)
def q11EdgeS001G033082P03AtanRatio : Rat := ((161541148512500000000 : Rat) / 2223663977281569127551)
def q11EdgeS001G033082P03AtanDown : Rat := ((39937772291 : Rat) / 549755813888)
def q11EdgeS001G033082P03AtanUp : Rat := ((79875544583 : Rat) / 1099511627776)
def q11EdgeS001G033082P03AtanIndex : Nat := 0
theorem q11EdgeS001G033082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G033082P03AtanArgument = q11EdgeS001G033082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G033082P03AtanArgument = N3.frac (2223663977281569127551) (161541148512500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (161541148512500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 161541148512499999999 rfl
  have hInt5 : (0 : Int) * 161541148512500000000 ≤ (2223663977281569127551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2223663977281569127551 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G033082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G033082P03AtanMagnitude = N3.frac (2223663977281569127551) (161541148512500000000) := rfl
  have hInt8 : (161541148512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (161541148512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2223663977281569127551 : Int) * 161541148512500000000 = (2223663977281569127551 : Int) * 161541148512500000000 := rfl
  have hBridge11 : q11EdgeS001G033082P03AtanArgument = q11EdgeS001G033082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G033082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G033082P03AtanMagnitude = q11EdgeS001G033082P03AtanReduced := by
  have hBridge1 : q11EdgeS001G033082P03AtanMagnitude = N3.frac (2223663977281569127551) (161541148512500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (161541148512500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 161541148512499999999 rfl
  have hInt5 : (1 : Int) * 161541148512500000000 < (2223663977281569127551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2062122828769069127550 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G033082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (161541148512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2223663977281569127551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2223663977281569127551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 161541148512500000000 * (2223663977281569127551 : Int) = (161541148512500000000 : Int) * 1 * (2223663977281569127551 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G033082P03AtanMagnitude) = N3.frac (161541148512500000000) (2223663977281569127551) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G033082P03AtanReduced = N3.frac (161541148512500000000) (2223663977281569127551) := rfl
  have hInt14 : (2223663977281569127551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2223663977281569127551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (161541148512500000000 : Int) * 2223663977281569127551 = (161541148512500000000 : Int) * 2223663977281569127551 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G033082P03AtanMagnitude) = q11EdgeS001G033082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G033082P03AtanIndex_exact : atIdx q11EdgeS001G033082P03AtanReduced = q11EdgeS001G033082P03AtanIndex := by
  have hBridge1 : q11EdgeS001G033082P03AtanReduced = N3.frac (161541148512500000000) (2223663977281569127551) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2223663977281569127551 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2223663977281569127550 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (161541148512500000000 : Int) * 8 < (1 : Int) * 2223663977281569127551 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 931334789181569127550 rfl
  have hBridge13 : q11EdgeS001G033082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G033082P03AtanIndex]
theorem q11EdgeS001G033082P03AtanRatio_exact : (q11EdgeS001G033082P03AtanReduced - (q11EdgeS001G033082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G033082P03AtanReduced * ((q11EdgeS001G033082P03AtanIndex : Rat) / 4)) = q11EdgeS001G033082P03AtanRatio := by
  have hBridge1 : q11EdgeS001G033082P03AtanReduced = N3.frac (161541148512500000000) (2223663977281569127551) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G033082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G033082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G033082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G033082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2223663977281569127551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2223663977281569127551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((161541148512500000000 : Int) * 1 - (0 : Int) * 2223663977281569127551) * (2223663977281569127551 : Int) = (161541148512500000000 : Int) * 2223663977281569127551 * 1 := rfl
  have hBridge16 : (q11EdgeS001G033082P03AtanReduced - ((q11EdgeS001G033082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (161541148512500000000) (2223663977281569127551) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2223663977281569127551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (161541148512500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2223663977281569127551 * 1 := rfl
  have hBridge22 : (q11EdgeS001G033082P03AtanReduced * ((q11EdgeS001G033082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G033082P03AtanReduced * ((q11EdgeS001G033082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2223663977281569127551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2223663977281569127551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (161541148512500000000 : Int) * 1 * (2223663977281569127551 : Int) = (161541148512500000000 : Int) * 2223663977281569127551 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G033082P03AtanReduced - ((q11EdgeS001G033082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G033082P03AtanReduced * ((q11EdgeS001G033082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (161541148512500000000) (2223663977281569127551) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G033082P03AtanRatio = N3.frac (161541148512500000000) (2223663977281569127551) := rfl
  have hInt35 : (2223663977281569127551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2223663977281569127551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (161541148512500000000 : Int) * 2223663977281569127551 = (161541148512500000000 : Int) * 2223663977281569127551 := rfl
  have hBridge38 : ((q11EdgeS001G033082P03AtanReduced - ((q11EdgeS001G033082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G033082P03AtanReduced * ((q11EdgeS001G033082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G033082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G033082P03AtanDown_exact : rdn q11EdgeS001G033082P03AtanRatio = q11EdgeS001G033082P03AtanDown := by
  have hBridge1 : q11EdgeS001G033082P03AtanRatio = N3.frac (161541148512500000000) (2223663977281569127551) := rfl
  have hInt2 : 0 < (2223663977281569127551 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (79875544582 : Int) * 2223663977281569127551 ≤ (161541148512500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1042026068585255021318 rfl
  have hInt4 : (161541148512500000000 : Int) * 1099511627776 < ((79875544582 : Int)+1) * 2223663977281569127551 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1181637908696314106232 rfl
  have hBridge5 : (rdn q11EdgeS001G033082P03AtanRatio) = N3.frac (79875544582) 1099511627776 := root129_rdn_cert (79875544582 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G033082P03AtanDown = N3.frac (39937772291) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (79875544582 : Int) * 549755813888 = (39937772291 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G033082P03AtanRatio) = q11EdgeS001G033082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G033082P03AtanUp_exact : rup q11EdgeS001G033082P03AtanRatio = q11EdgeS001G033082P03AtanUp := by
  have hBridge1 : q11EdgeS001G033082P03AtanRatio = N3.frac (161541148512500000000) (2223663977281569127551) := rfl
  have hInt2 : 0 < (2223663977281569127551 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((79875544583 : Int)-1) * 2223663977281569127551 < (161541148512500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1042026068585255021317 rfl
  have hInt4 : (161541148512500000000 : Int) * 1099511627776 ≤ (79875544583 : Int) * 2223663977281569127551 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1181637908696314106233 rfl
  have hBridge5 : (rup q11EdgeS001G033082P03AtanRatio) = N3.frac (79875544583) 1099511627776 := root129_rup_cert (79875544583 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G033082P03AtanUp = N3.frac (79875544583) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (79875544583 : Int) * 1099511627776 = (79875544583 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G033082P03AtanRatio) = q11EdgeS001G033082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G033082P03AtanH0 : Rat := ((8722466165527502208558918196918152372885522953598200297497055844227707838374203195370116754244721069377618215029673058317 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G033082P03AtanH1 : Rat := ((9606571863875884388049267969425379537475692785729675248196915629538572113033905739609098270187803 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G033082P03AtanH2 : Rat := ((19059816210033064125282738418209715414869788960544630598322578860788235517 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G033082P03AtanH3 : Rat := ((9006082506530202957959743876935999540652837072879 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G033082P03AtanH4 : Rat := ((3310190773040120323943855 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G033082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G033082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G033082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G033082P03AtanP1 : Rat := ((1595025655567767388681 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G033082P03AtanP2 : Rat := ((2544106841919386127359463029759641726919761 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G033082P03AtanP3 : Rat := ((4057915683366911213151476466932076652266515295843813004586625241 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G033082P03AtanP4 : Rat := ((6472479623101032354116685171377212980921254802574684484915085811309774743940932297121 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G033082P03AtanP5 : Rat := ((10323771053985740115700213935036850807093062123503818519917681171043303675967227921263746196500004984287401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G033082P03AtanP6 : Rat := ((16466679693315146021366488257874497683449810215746384184146701711110300704687514114123196378616448209028630220004997101378308081 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G033082P03AtanH6_exact : hsum (-q11EdgeS001G033082P03AtanDown ^ 2) 6 0 = q11EdgeS001G033082P03AtanH6 := by
  have hBridge1 : q11EdgeS001G033082P03AtanDown = N3.frac (39937772291) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39937772291 : Int) * (39937772291 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1595025655567767388681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G033082P03AtanDown * q11EdgeS001G033082P03AtanDown) = N3.frac (1595025655567767388681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P03AtanDown ^ 2) = (q11EdgeS001G033082P03AtanDown * q11EdgeS001G033082P03AtanDown) := pow_two q11EdgeS001G033082P03AtanDown
  have hBridge8 : (q11EdgeS001G033082P03AtanDown ^ 2) = N3.frac (1595025655567767388681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P03AtanDown ^ 2)) = N3.frac (-1595025655567767388681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1595025655567767388681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G033082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G033082P03AtanH5_exact : hsum (-q11EdgeS001G033082P03AtanDown ^ 2) 5 1 = q11EdgeS001G033082P03AtanH5 := by
  have hBridge1 : q11EdgeS001G033082P03AtanDown = N3.frac (39937772291) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39937772291 : Int) * (39937772291 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1595025655567767388681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G033082P03AtanDown * q11EdgeS001G033082P03AtanDown) = N3.frac (1595025655567767388681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P03AtanDown ^ 2) = (q11EdgeS001G033082P03AtanDown * q11EdgeS001G033082P03AtanDown) := pow_two q11EdgeS001G033082P03AtanDown
  have hBridge8 : (q11EdgeS001G033082P03AtanDown ^ 2) = N3.frac (1595025655567767388681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P03AtanDown ^ 2)) = N3.frac (-1595025655567767388681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1595025655567767388681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1595025655567767388681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G033082P03AtanDown ^ 2)) * q11EdgeS001G033082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G033082P03AtanDown ^ 2)) * q11EdgeS001G033082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G033082P03AtanDown ^ 2)) * q11EdgeS001G033082P03AtanH6)) = q11EdgeS001G033082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082P03AtanDown ^ 2) 5 0 q11EdgeS001G033082P03AtanH6 q11EdgeS001G033082P03AtanH5 q11EdgeS001G033082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_21cc010758fffbf9 : q11EdgeS001G033082P03AtanH4 = N3.frac (3310190773040120323943855) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G033082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P03AtanH4_exact : hsum (-q11EdgeS001G033082P03AtanDown ^ 2) 4 2 = q11EdgeS001G033082P03AtanH4 := by
  have hBridge1 : q11EdgeS001G033082P03AtanDown = N3.frac (39937772291) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39937772291 : Int) * (39937772291 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1595025655567767388681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G033082P03AtanDown * q11EdgeS001G033082P03AtanDown) = N3.frac (1595025655567767388681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P03AtanDown ^ 2) = (q11EdgeS001G033082P03AtanDown * q11EdgeS001G033082P03AtanDown) := pow_two q11EdgeS001G033082P03AtanDown
  have hBridge8 : (q11EdgeS001G033082P03AtanDown ^ 2) = N3.frac (1595025655567767388681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P03AtanDown ^ 2)) = N3.frac (-1595025655567767388681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1595025655567767388681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P03AtanH4 = N3.frac (3310190773040120323943855) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_21cc010758fffbf9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1595025655567767388681 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1595025655567767388681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G033082P03AtanDown ^ 2)) * q11EdgeS001G033082P03AtanH5) = N3.frac (-1595025655567767388681) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1595025655567767388681 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3310190773040120323943855 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G033082P03AtanDown ^ 2)) * q11EdgeS001G033082P03AtanH5)) = N3.frac (3310190773040120323943855) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3310190773040120323943855 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3310190773040120323943855 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G033082P03AtanDown ^ 2)) * q11EdgeS001G033082P03AtanH5)) = q11EdgeS001G033082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082P03AtanDown ^ 2) 4 1 q11EdgeS001G033082P03AtanH5 q11EdgeS001G033082P03AtanH4 q11EdgeS001G033082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9177797edffd7266 : q11EdgeS001G033082P03AtanH3 = N3.frac (9006082506530202957959743876935999540652837072879) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G033082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P03AtanH3_exact : hsum (-q11EdgeS001G033082P03AtanDown ^ 2) 3 3 = q11EdgeS001G033082P03AtanH3 := by
  have hBridge1 : q11EdgeS001G033082P03AtanDown = N3.frac (39937772291) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39937772291 : Int) * (39937772291 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1595025655567767388681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G033082P03AtanDown * q11EdgeS001G033082P03AtanDown) = N3.frac (1595025655567767388681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P03AtanDown ^ 2) = (q11EdgeS001G033082P03AtanDown * q11EdgeS001G033082P03AtanDown) := pow_two q11EdgeS001G033082P03AtanDown
  have hBridge8 : (q11EdgeS001G033082P03AtanDown ^ 2) = N3.frac (1595025655567767388681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P03AtanDown ^ 2)) = N3.frac (-1595025655567767388681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1595025655567767388681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P03AtanH3 = N3.frac (9006082506530202957959743876935999540652837072879) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9177797edffd7266
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082P03AtanH4 = N3.frac (3310190773040120323943855) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_21cc010758fffbf9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1595025655567767388681 : Int) * (3310190773040120323943855 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-5279839207822692632222289356571663352606505255 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082P03AtanDown ^ 2)) * q11EdgeS001G033082P03AtanH4) = N3.frac (-5279839207822692632222289356571663352606505255) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-5279839207822692632222289356571663352606505255 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9006082506530202957959743876935999540652837072879 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G033082P03AtanDown ^ 2)) * q11EdgeS001G033082P03AtanH4)) = N3.frac (9006082506530202957959743876935999540652837072879) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9006082506530202957959743876935999540652837072879 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9006082506530202957959743876935999540652837072879 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G033082P03AtanDown ^ 2)) * q11EdgeS001G033082P03AtanH4)) = q11EdgeS001G033082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082P03AtanDown ^ 2) 3 2 q11EdgeS001G033082P03AtanH4 q11EdgeS001G033082P03AtanH3 q11EdgeS001G033082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8abf51a203d3ea28 : q11EdgeS001G033082P03AtanH2 = N3.frac (19059816210033064125282738418209715414869788960544630598322578860788235517) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G033082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P03AtanH2_exact : hsum (-q11EdgeS001G033082P03AtanDown ^ 2) 2 4 = q11EdgeS001G033082P03AtanH2 := by
  have hBridge1 : q11EdgeS001G033082P03AtanDown = N3.frac (39937772291) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39937772291 : Int) * (39937772291 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1595025655567767388681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G033082P03AtanDown * q11EdgeS001G033082P03AtanDown) = N3.frac (1595025655567767388681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P03AtanDown ^ 2) = (q11EdgeS001G033082P03AtanDown * q11EdgeS001G033082P03AtanDown) := pow_two q11EdgeS001G033082P03AtanDown
  have hBridge8 : (q11EdgeS001G033082P03AtanDown ^ 2) = N3.frac (1595025655567767388681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P03AtanDown ^ 2)) = N3.frac (-1595025655567767388681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1595025655567767388681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P03AtanH2 = N3.frac (19059816210033064125282738418209715414869788960544630598322578860788235517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8abf51a203d3ea28
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082P03AtanH3 = N3.frac (9006082506530202957959743876935999540652837072879) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9177797edffd7266
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1595025655567767388681 : Int) * (9006082506530202957959743876935999540652837072879 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-14364932654075738697280966404439827864937022062336186517587657516682599 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082P03AtanDown ^ 2)) * q11EdgeS001G033082P03AtanH3) = N3.frac (-14364932654075738697280966404439827864937022062336186517587657516682599) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-14364932654075738697280966404439827864937022062336186517587657516682599 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19059816210033064125282738418209715414869788960544630598322578860788235517 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G033082P03AtanDown ^ 2)) * q11EdgeS001G033082P03AtanH3)) = N3.frac (19059816210033064125282738418209715414869788960544630598322578860788235517) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19059816210033064125282738418209715414869788960544630598322578860788235517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19059816210033064125282738418209715414869788960544630598322578860788235517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G033082P03AtanDown ^ 2)) * q11EdgeS001G033082P03AtanH3)) = q11EdgeS001G033082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082P03AtanDown ^ 2) 2 3 q11EdgeS001G033082P03AtanH3 q11EdgeS001G033082P03AtanH2 q11EdgeS001G033082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f8b9d91144f17f2f : q11EdgeS001G033082P03AtanH1 = N3.frac (9606571863875884388049267969425379537475692785729675248196915629538572113033905739609098270187803) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G033082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P03AtanH1_exact : hsum (-q11EdgeS001G033082P03AtanDown ^ 2) 1 5 = q11EdgeS001G033082P03AtanH1 := by
  have hBridge1 : q11EdgeS001G033082P03AtanDown = N3.frac (39937772291) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39937772291 : Int) * (39937772291 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1595025655567767388681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G033082P03AtanDown * q11EdgeS001G033082P03AtanDown) = N3.frac (1595025655567767388681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P03AtanDown ^ 2) = (q11EdgeS001G033082P03AtanDown * q11EdgeS001G033082P03AtanDown) := pow_two q11EdgeS001G033082P03AtanDown
  have hBridge8 : (q11EdgeS001G033082P03AtanDown ^ 2) = N3.frac (1595025655567767388681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P03AtanDown ^ 2)) = N3.frac (-1595025655567767388681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1595025655567767388681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P03AtanH1 = N3.frac (9606571863875884388049267969425379537475692785729675248196915629538572113033905739609098270187803) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f8b9d91144f17f2f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082P03AtanH2 = N3.frac (19059816210033064125282738418209715414869788960544630598322578860788235517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8abf51a203d3ea28
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1595025655567767388681 : Int) * (19059816210033064125282738418209715414869788960544630598322578860788235517 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-30400895845409147756396368956779417079478008496629241212588499503083290390468616939812707983077 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082P03AtanDown ^ 2)) * q11EdgeS001G033082P03AtanH2) = N3.frac (-30400895845409147756396368956779417079478008496629241212588499503083290390468616939812707983077) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-30400895845409147756396368956779417079478008496629241212588499503083290390468616939812707983077 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9606571863875884388049267969425379537475692785729675248196915629538572113033905739609098270187803 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G033082P03AtanDown ^ 2)) * q11EdgeS001G033082P03AtanH2)) = N3.frac (9606571863875884388049267969425379537475692785729675248196915629538572113033905739609098270187803) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9606571863875884388049267969425379537475692785729675248196915629538572113033905739609098270187803 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9606571863875884388049267969425379537475692785729675248196915629538572113033905739609098270187803 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G033082P03AtanDown ^ 2)) * q11EdgeS001G033082P03AtanH2)) = q11EdgeS001G033082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082P03AtanDown ^ 2) 1 4 q11EdgeS001G033082P03AtanH2 q11EdgeS001G033082P03AtanH1 q11EdgeS001G033082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_60241bd636d0f054 : q11EdgeS001G033082P03AtanH0 = N3.frac (8722466165527502208558918196918152372885522953598200297497055844227707838374203195370116754244721069377618215029673058317) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G033082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P03AtanH0_exact : hsum (-q11EdgeS001G033082P03AtanDown ^ 2) 0 6 = q11EdgeS001G033082P03AtanH0 := by
  have hBridge1 : q11EdgeS001G033082P03AtanDown = N3.frac (39937772291) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39937772291 : Int) * (39937772291 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1595025655567767388681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G033082P03AtanDown * q11EdgeS001G033082P03AtanDown) = N3.frac (1595025655567767388681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P03AtanDown ^ 2) = (q11EdgeS001G033082P03AtanDown * q11EdgeS001G033082P03AtanDown) := pow_two q11EdgeS001G033082P03AtanDown
  have hBridge8 : (q11EdgeS001G033082P03AtanDown ^ 2) = N3.frac (1595025655567767388681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P03AtanDown ^ 2)) = N3.frac (-1595025655567767388681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1595025655567767388681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P03AtanH0 = N3.frac (8722466165527502208558918196918152372885522953598200297497055844227707838374203195370116754244721069377618215029673058317) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_60241bd636d0f054
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082P03AtanH1 = N3.frac (9606571863875884388049267969425379537475692785729675248196915629538572113033905739609098270187803) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f8b9d91144f17f2f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1595025655567767388681 : Int) * (9606571863875884388049267969425379537475692785729675248196915629538572113033905739609098270187803 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-15322728584937501556081735689695424528960027020217155587157701097823421673018229817110930438557823127659608100766457843 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082P03AtanDown ^ 2)) * q11EdgeS001G033082P03AtanH1) = N3.frac (-15322728584937501556081735689695424528960027020217155587157701097823421673018229817110930438557823127659608100766457843) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-15322728584937501556081735689695424528960027020217155587157701097823421673018229817110930438557823127659608100766457843 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8722466165527502208558918196918152372885522953598200297497055844227707838374203195370116754244721069377618215029673058317 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G033082P03AtanDown ^ 2)) * q11EdgeS001G033082P03AtanH1)) = N3.frac (8722466165527502208558918196918152372885522953598200297497055844227707838374203195370116754244721069377618215029673058317) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8722466165527502208558918196918152372885522953598200297497055844227707838374203195370116754244721069377618215029673058317 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8722466165527502208558918196918152372885522953598200297497055844227707838374203195370116754244721069377618215029673058317 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G033082P03AtanDown ^ 2)) * q11EdgeS001G033082P03AtanH1)) = q11EdgeS001G033082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082P03AtanDown ^ 2) 0 5 q11EdgeS001G033082P03AtanH1 q11EdgeS001G033082P03AtanH0 q11EdgeS001G033082P03AtanH1_exact hBridge33
theorem q11EdgeS001G033082P03AtanP0_exact : (q11EdgeS001G033082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G033082P03AtanP0 := by
  have hBridge1 : q11EdgeS001G033082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G033082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b8e27884ff52c4fe : q11EdgeS001G033082P03AtanP1 = N3.frac (1595025655567767388681) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G033082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P03AtanP1_exact : (q11EdgeS001G033082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G033082P03AtanP1 := by
  have hBridge1 : q11EdgeS001G033082P03AtanP1 = N3.frac (1595025655567767388681) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b8e27884ff52c4fe
  have hBridge2 : q11EdgeS001G033082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G033082P03AtanDown = N3.frac (39937772291) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39937772291 : Int) * (39937772291 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1595025655567767388681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G033082P03AtanDown * q11EdgeS001G033082P03AtanDown) = N3.frac (1595025655567767388681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P03AtanDown ^ 2) = (q11EdgeS001G033082P03AtanDown * q11EdgeS001G033082P03AtanDown) := pow_two q11EdgeS001G033082P03AtanDown
  have hBridge10 : (q11EdgeS001G033082P03AtanDown ^ 2) = N3.frac (1595025655567767388681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1595025655567767388681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1595025655567767388681 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P03AtanP0 * (q11EdgeS001G033082P03AtanDown ^ 2)) = N3.frac (1595025655567767388681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1595025655567767388681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1595025655567767388681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082P03AtanP0 * (q11EdgeS001G033082P03AtanDown ^ 2)) = q11EdgeS001G033082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P03AtanDown ^ 2) 0 q11EdgeS001G033082P03AtanP0 q11EdgeS001G033082P03AtanP1 q11EdgeS001G033082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3a13879d1d1f98ed : q11EdgeS001G033082P03AtanP2 = N3.frac (2544106841919386127359463029759641726919761) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G033082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P03AtanP2_exact : (q11EdgeS001G033082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G033082P03AtanP2 := by
  have hBridge1 : q11EdgeS001G033082P03AtanP2 = N3.frac (2544106841919386127359463029759641726919761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3a13879d1d1f98ed
  have hBridge2 : q11EdgeS001G033082P03AtanP1 = N3.frac (1595025655567767388681) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b8e27884ff52c4fe
  have hBridge3 : q11EdgeS001G033082P03AtanDown = N3.frac (39937772291) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39937772291 : Int) * (39937772291 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1595025655567767388681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G033082P03AtanDown * q11EdgeS001G033082P03AtanDown) = N3.frac (1595025655567767388681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P03AtanDown ^ 2) = (q11EdgeS001G033082P03AtanDown * q11EdgeS001G033082P03AtanDown) := pow_two q11EdgeS001G033082P03AtanDown
  have hBridge10 : (q11EdgeS001G033082P03AtanDown ^ 2) = N3.frac (1595025655567767388681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1595025655567767388681 : Int) * (1595025655567767388681 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2544106841919386127359463029759641726919761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P03AtanP1 * (q11EdgeS001G033082P03AtanDown ^ 2)) = N3.frac (2544106841919386127359463029759641726919761) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2544106841919386127359463029759641726919761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2544106841919386127359463029759641726919761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082P03AtanP1 * (q11EdgeS001G033082P03AtanDown ^ 2)) = q11EdgeS001G033082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P03AtanDown ^ 2) 1 q11EdgeS001G033082P03AtanP1 q11EdgeS001G033082P03AtanP2 q11EdgeS001G033082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2286182ccc98b577 : q11EdgeS001G033082P03AtanP3 = N3.frac (4057915683366911213151476466932076652266515295843813004586625241) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G033082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P03AtanP3_exact : (q11EdgeS001G033082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G033082P03AtanP3 := by
  have hBridge1 : q11EdgeS001G033082P03AtanP3 = N3.frac (4057915683366911213151476466932076652266515295843813004586625241) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2286182ccc98b577
  have hBridge2 : q11EdgeS001G033082P03AtanP2 = N3.frac (2544106841919386127359463029759641726919761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3a13879d1d1f98ed
  have hBridge3 : q11EdgeS001G033082P03AtanDown = N3.frac (39937772291) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39937772291 : Int) * (39937772291 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1595025655567767388681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G033082P03AtanDown * q11EdgeS001G033082P03AtanDown) = N3.frac (1595025655567767388681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P03AtanDown ^ 2) = (q11EdgeS001G033082P03AtanDown * q11EdgeS001G033082P03AtanDown) := pow_two q11EdgeS001G033082P03AtanDown
  have hBridge10 : (q11EdgeS001G033082P03AtanDown ^ 2) = N3.frac (1595025655567767388681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2544106841919386127359463029759641726919761 : Int) * (1595025655567767388681 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (4057915683366911213151476466932076652266515295843813004586625241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P03AtanP2 * (q11EdgeS001G033082P03AtanDown ^ 2)) = N3.frac (4057915683366911213151476466932076652266515295843813004586625241) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4057915683366911213151476466932076652266515295843813004586625241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (4057915683366911213151476466932076652266515295843813004586625241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082P03AtanP2 * (q11EdgeS001G033082P03AtanDown ^ 2)) = q11EdgeS001G033082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P03AtanDown ^ 2) 2 q11EdgeS001G033082P03AtanP2 q11EdgeS001G033082P03AtanP3 q11EdgeS001G033082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f84474b8cce7faf6 : q11EdgeS001G033082P03AtanP4 = N3.frac (6472479623101032354116685171377212980921254802574684484915085811309774743940932297121) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G033082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P03AtanP4_exact : (q11EdgeS001G033082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G033082P03AtanP4 := by
  have hBridge1 : q11EdgeS001G033082P03AtanP4 = N3.frac (6472479623101032354116685171377212980921254802574684484915085811309774743940932297121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f84474b8cce7faf6
  have hBridge2 : q11EdgeS001G033082P03AtanP3 = N3.frac (4057915683366911213151476466932076652266515295843813004586625241) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2286182ccc98b577
  have hBridge3 : q11EdgeS001G033082P03AtanDown = N3.frac (39937772291) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39937772291 : Int) * (39937772291 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1595025655567767388681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G033082P03AtanDown * q11EdgeS001G033082P03AtanDown) = N3.frac (1595025655567767388681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P03AtanDown ^ 2) = (q11EdgeS001G033082P03AtanDown * q11EdgeS001G033082P03AtanDown) := pow_two q11EdgeS001G033082P03AtanDown
  have hBridge10 : (q11EdgeS001G033082P03AtanDown ^ 2) = N3.frac (1595025655567767388681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4057915683366911213151476466932076652266515295843813004586625241 : Int) * (1595025655567767388681 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (6472479623101032354116685171377212980921254802574684484915085811309774743940932297121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P03AtanP3 * (q11EdgeS001G033082P03AtanDown ^ 2)) = N3.frac (6472479623101032354116685171377212980921254802574684484915085811309774743940932297121) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6472479623101032354116685171377212980921254802574684484915085811309774743940932297121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (6472479623101032354116685171377212980921254802574684484915085811309774743940932297121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082P03AtanP3 * (q11EdgeS001G033082P03AtanDown ^ 2)) = q11EdgeS001G033082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P03AtanDown ^ 2) 3 q11EdgeS001G033082P03AtanP3 q11EdgeS001G033082P03AtanP4 q11EdgeS001G033082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ec8d3063d0844a80 : q11EdgeS001G033082P03AtanP5 = N3.frac (10323771053985740115700213935036850807093062123503818519917681171043303675967227921263746196500004984287401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G033082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P03AtanP5_exact : (q11EdgeS001G033082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G033082P03AtanP5 := by
  have hBridge1 : q11EdgeS001G033082P03AtanP5 = N3.frac (10323771053985740115700213935036850807093062123503818519917681171043303675967227921263746196500004984287401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ec8d3063d0844a80
  have hBridge2 : q11EdgeS001G033082P03AtanP4 = N3.frac (6472479623101032354116685171377212980921254802574684484915085811309774743940932297121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f84474b8cce7faf6
  have hBridge3 : q11EdgeS001G033082P03AtanDown = N3.frac (39937772291) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39937772291 : Int) * (39937772291 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1595025655567767388681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G033082P03AtanDown * q11EdgeS001G033082P03AtanDown) = N3.frac (1595025655567767388681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P03AtanDown ^ 2) = (q11EdgeS001G033082P03AtanDown * q11EdgeS001G033082P03AtanDown) := pow_two q11EdgeS001G033082P03AtanDown
  have hBridge10 : (q11EdgeS001G033082P03AtanDown ^ 2) = N3.frac (1595025655567767388681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6472479623101032354116685171377212980921254802574684484915085811309774743940932297121 : Int) * (1595025655567767388681 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (10323771053985740115700213935036850807093062123503818519917681171043303675967227921263746196500004984287401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P03AtanP4 * (q11EdgeS001G033082P03AtanDown ^ 2)) = N3.frac (10323771053985740115700213935036850807093062123503818519917681171043303675967227921263746196500004984287401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10323771053985740115700213935036850807093062123503818519917681171043303675967227921263746196500004984287401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (10323771053985740115700213935036850807093062123503818519917681171043303675967227921263746196500004984287401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082P03AtanP4 * (q11EdgeS001G033082P03AtanDown ^ 2)) = q11EdgeS001G033082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P03AtanDown ^ 2) 4 q11EdgeS001G033082P03AtanP4 q11EdgeS001G033082P03AtanP5 q11EdgeS001G033082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_dc9e9aa60820d33e : q11EdgeS001G033082P03AtanP6 = N3.frac (16466679693315146021366488257874497683449810215746384184146701711110300704687514114123196378616448209028630220004997101378308081) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G033082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P03AtanP6_exact : (q11EdgeS001G033082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G033082P03AtanP6 := by
  have hBridge1 : q11EdgeS001G033082P03AtanP6 = N3.frac (16466679693315146021366488257874497683449810215746384184146701711110300704687514114123196378616448209028630220004997101378308081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_dc9e9aa60820d33e
  have hBridge2 : q11EdgeS001G033082P03AtanP5 = N3.frac (10323771053985740115700213935036850807093062123503818519917681171043303675967227921263746196500004984287401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ec8d3063d0844a80
  have hBridge3 : q11EdgeS001G033082P03AtanDown = N3.frac (39937772291) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39937772291 : Int) * (39937772291 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1595025655567767388681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G033082P03AtanDown * q11EdgeS001G033082P03AtanDown) = N3.frac (1595025655567767388681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P03AtanDown ^ 2) = (q11EdgeS001G033082P03AtanDown * q11EdgeS001G033082P03AtanDown) := pow_two q11EdgeS001G033082P03AtanDown
  have hBridge10 : (q11EdgeS001G033082P03AtanDown ^ 2) = N3.frac (1595025655567767388681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10323771053985740115700213935036850807093062123503818519917681171043303675967227921263746196500004984287401 : Int) * (1595025655567767388681 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (16466679693315146021366488257874497683449810215746384184146701711110300704687514114123196378616448209028630220004997101378308081 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P03AtanP5 * (q11EdgeS001G033082P03AtanDown ^ 2)) = N3.frac (16466679693315146021366488257874497683449810215746384184146701711110300704687514114123196378616448209028630220004997101378308081) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16466679693315146021366488257874497683449810215746384184146701711110300704687514114123196378616448209028630220004997101378308081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (16466679693315146021366488257874497683449810215746384184146701711110300704687514114123196378616448209028630220004997101378308081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082P03AtanP5 * (q11EdgeS001G033082P03AtanDown ^ 2)) = q11EdgeS001G033082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P03AtanDown ^ 2) 5 q11EdgeS001G033082P03AtanP5 q11EdgeS001G033082P03AtanP6 q11EdgeS001G033082P03AtanP5_exact hBridge19
def q11EdgeS001G033082P03AtanSeries : QI := ⟨((1368693308700443830689226535631795096675456118411301697367283477880406171280039505159318187475597862199264432946810100708446492653030130827406840314892277269 : Rat) / (45045 * 2 ^ 507)), ((1368693308717613813377485159004129875930172943372229241675653671709000337746370605284857443460535627360096421492338562602757923683647554652800494344410606059 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G033082P03AtanShifted : QI := ⟨((1368693308700443830689226535631795096675456118411301697367283477880406171280039505159318187475597862199264432946810100708446492653030130827406840314892277269 : Rat) / (45045 * 2 ^ 507)), ((1368693308717613813377485159004129875930172943372229241675653671709000337746370605284857443460535627360096421492338562602757923683647554652800494344410606059 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G033082P03AtanPositive : QI := ⟨((539357454370724148883589070981284716585912724656307921455778268936766617195321035576899684326082614565712927165697353329512319032760801839223715472950296830075468011038721 : Rat) / (859165191650390625 * 2 ^ 507)), ((539357454371051640315447640060288071116189081698483806365366001710462762685383501441426606131936054792623533652650582998319976523872443295837335782303712311819391149774847 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G033082P03AtanValue : QI := ⟨((205921669081 : Rat) / 137438953472), ((823686676325 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_73a20496488851d6 : q11EdgeS001G033082P03AtanSeries.lo = N3.frac (1368693308700443830689226535631795096675456118411301697367283477880406171280039505159318187475597862199264432946810100708446492653030130827406840314892277269) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G033082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ec724c28ef28269a : q11EdgeS001G033082P03AtanSeries.hi = N3.frac (1368693308717613813377485159004129875930172943372229241675653671709000337746370605284857443460535627360096421492338562602757923683647554652800494344410606059) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G033082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P03AtanSeries_exact : atser q11EdgeS001G033082P03AtanRatio = q11EdgeS001G033082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G033082P03AtanRatio q11EdgeS001G033082P03AtanDown q11EdgeS001G033082P03AtanUp q11EdgeS001G033082P03AtanH0 q11EdgeS001G033082P03AtanP6 q11EdgeS001G033082P03AtanSeries
    q11EdgeS001G033082P03AtanDown_exact q11EdgeS001G033082P03AtanUp_exact q11EdgeS001G033082P03AtanH0_exact q11EdgeS001G033082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P03AtanDown = N3.frac (39937772291) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G033082P03AtanUp = N3.frac (79875544583) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G033082P03AtanH0 = N3.frac (8722466165527502208558918196918152372885522953598200297497055844227707838374203195370116754244721069377618215029673058317) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_60241bd636d0f054
  have hBridge7 : q11EdgeS001G033082P03AtanP6 = N3.frac (16466679693315146021366488257874497683449810215746384184146701711110300704687514114123196378616448209028630220004997101378308081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_dc9e9aa60820d33e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (39937772291 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39937772291 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G033082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (39937772291 : Int) * (8722466165527502208558918196918152372885522953598200297497055844227707838374203195370116754244721069377618215029673058317 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (348355867534789297103425666205813467432743338331258682588845873549676962401864758865256308397109677757613329363788956411241909694247 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G033082P03AtanDown * q11EdgeS001G033082P03AtanH0) = N3.frac (348355867534789297103425666205813467432743338331258682588845873549676962401864758865256308397109677757613329363788956411241909694247) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (39937772291 : Int) * (16466679693315146021366488257874497683449810215746384184146701711110300704687514114123196378616448209028630220004997101378308081 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (657642503980454016702749428701316976137625519723644674153054785077023254328346775000700804090259530199380204026200807116961910385823183571 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G033082P03AtanDown * q11EdgeS001G033082P03AtanP6) = N3.frac (657642503980454016702749428701316976137625519723644674153054785077023254328346775000700804090259530199380204026200807116961910385823183571) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (657642503980454016702749428701316976137625519723644674153054785077023254328346775000700804090259530199380204026200807116961910385823183571 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (657642503980454016702749428701316976137625519723644674153054785077023254328346775000700804090259530199380204026200807116961910385823183571 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G033082P03AtanDown * q11EdgeS001G033082P03AtanP6) / (13 : Rat)) = N3.frac (657642503980454016702749428701316976137625519723644674153054785077023254328346775000700804090259530199380204026200807116961910385823183571) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((348355867534789297103425666205813467432743338331258682588845873549676962401864758865256308397109677757613329363788956411241909694247 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (657642503980454016702749428701316976137625519723644674153054785077023254328346775000700804090259530199380204026200807116961910385823183571 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1368693308700443830689226535631795096675456118411301697367283477880406171280039505159318187475597862199264432946810100708446492653030130827406840314892277269 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G033082P03AtanDown * q11EdgeS001G033082P03AtanH0) - ((q11EdgeS001G033082P03AtanDown * q11EdgeS001G033082P03AtanP6) / (13 : Rat))) = N3.frac (1368693308700443830689226535631795096675456118411301697367283477880406171280039505159318187475597862199264432946810100708446492653030130827406840314892277269) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((348355867534789297103425666205813467432743338331258682588845873549676962401864758865256308397109677757613329363788956411241909694247 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (657642503980454016702749428701316976137625519723644674153054785077023254328346775000700804090259530199380204026200807116961910385823183571 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1368693308700448388151779120178130846728997018537946331112135162737998051949700088930470682918748617055836778445354382413260394224623451373445814069554424299 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G033082P03AtanDown * q11EdgeS001G033082P03AtanH0) + ((q11EdgeS001G033082P03AtanDown * q11EdgeS001G033082P03AtanP6) / (13 : Rat))) = N3.frac (1368693308700448388151779120178130846728997018537946331112135162737998051949700088930470682918748617055836778445354382413260394224623451373445814069554424299) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((79875544583 : Int) * 549755813888 - (39937772291 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G033082P03AtanUp - q11EdgeS001G033082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1368693308700448388151779120178130846728997018537946331112135162737998051949700088930470682918748617055836778445354382413260394224623451373445814069554424299 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1368693308717613813377485159004129875930172943372229241675653671709000337746370605284857443460535627360096421492338562602757923683647554652800494344410606059 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G033082P03AtanDown * q11EdgeS001G033082P03AtanH0) + ((q11EdgeS001G033082P03AtanDown * q11EdgeS001G033082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G033082P03AtanUp - q11EdgeS001G033082P03AtanDown)) = N3.frac (1368693308717613813377485159004129875930172943372229241675653671709000337746370605284857443460535627360096421492338562602757923683647554652800494344410606059) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G033082P03AtanSeries.lo = N3.frac (1368693308700443830689226535631795096675456118411301697367283477880406171280039505159318187475597862199264432946810100708446492653030130827406840314892277269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_73a20496488851d6
  have hBridge52 : q11EdgeS001G033082P03AtanSeries.hi = N3.frac (1368693308717613813377485159004129875930172943372229241675653671709000337746370605284857443460535627360096421492338562602757923683647554652800494344410606059) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ec724c28ef28269a
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1368693308700443830689226535631795096675456118411301697367283477880406171280039505159318187475597862199264432946810100708446492653030130827406840314892277269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1368693308700443830689226535631795096675456118411301697367283477880406171280039505159318187475597862199264432946810100708446492653030130827406840314892277269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G033082P03AtanDown * q11EdgeS001G033082P03AtanH0) - ((q11EdgeS001G033082P03AtanDown * q11EdgeS001G033082P03AtanP6) / (13 : Rat))) = q11EdgeS001G033082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1368693308717613813377485159004129875930172943372229241675653671709000337746370605284857443460535627360096421492338562602757923683647554652800494344410606059 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1368693308717613813377485159004129875930172943372229241675653671709000337746370605284857443460535627360096421492338562602757923683647554652800494344410606059 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G033082P03AtanDown * q11EdgeS001G033082P03AtanH0) + ((q11EdgeS001G033082P03AtanDown * q11EdgeS001G033082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G033082P03AtanUp - q11EdgeS001G033082P03AtanDown)) = q11EdgeS001G033082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_799a512c4a1444f4 : q11EdgeS001G033082P03AtanShifted.lo = N3.frac (1368693308700443830689226535631795096675456118411301697367283477880406171280039505159318187475597862199264432946810100708446492653030130827406840314892277269) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G033082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a1dc8f9daec92c7d : q11EdgeS001G033082P03AtanShifted.hi = N3.frac (1368693308717613813377485159004129875930172943372229241675653671709000337746370605284857443460535627360096421492338562602757923683647554652800494344410606059) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G033082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P03AtanShifted_exact : atanS q11EdgeS001G033082P03AtanReduced = q11EdgeS001G033082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G033082P03AtanReduced q11EdgeS001G033082P03AtanRatio q11EdgeS001G033082P03AtanIndex q11EdgeS001G033082P03AtanSeries q11EdgeS001G033082P03AtanShifted
    q11EdgeS001G033082P03AtanIndex_exact q11EdgeS001G033082P03AtanRatio_exact q11EdgeS001G033082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P03AtanSeries.lo = N3.frac (1368693308700443830689226535631795096675456118411301697367283477880406171280039505159318187475597862199264432946810100708446492653030130827406840314892277269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_73a20496488851d6
  have hBridge5 : q11EdgeS001G033082P03AtanSeries.hi = N3.frac (1368693308717613813377485159004129875930172943372229241675653671709000337746370605284857443460535627360096421492338562602757923683647554652800494344410606059) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ec724c28ef28269a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1368693308700443830689226535631795096675456118411301697367283477880406171280039505159318187475597862199264432946810100708446492653030130827406840314892277269 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1368693308700443830689226535631795096675456118411301697367283477880406171280039505159318187475597862199264432946810100708446492653030130827406840314892277269 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G033082P03AtanSeries.lo) = N3.frac (1368693308700443830689226535631795096675456118411301697367283477880406171280039505159318187475597862199264432946810100708446492653030130827406840314892277269) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1368693308717613813377485159004129875930172943372229241675653671709000337746370605284857443460535627360096421492338562602757923683647554652800494344410606059 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1368693308717613813377485159004129875930172943372229241675653671709000337746370605284857443460535627360096421492338562602757923683647554652800494344410606059 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G033082P03AtanSeries.hi) = N3.frac (1368693308717613813377485159004129875930172943372229241675653671709000337746370605284857443460535627360096421492338562602757923683647554652800494344410606059) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G033082P03AtanShifted.lo = N3.frac (1368693308700443830689226535631795096675456118411301697367283477880406171280039505159318187475597862199264432946810100708446492653030130827406840314892277269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_799a512c4a1444f4
  have hBridge17 : q11EdgeS001G033082P03AtanShifted.hi = N3.frac (1368693308717613813377485159004129875930172943372229241675653671709000337746370605284857443460535627360096421492338562602757923683647554652800494344410606059) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a1dc8f9daec92c7d
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1368693308700443830689226535631795096675456118411301697367283477880406171280039505159318187475597862199264432946810100708446492653030130827406840314892277269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1368693308700443830689226535631795096675456118411301697367283477880406171280039505159318187475597862199264432946810100708446492653030130827406840314892277269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G033082P03AtanSeries.lo) = q11EdgeS001G033082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1368693308717613813377485159004129875930172943372229241675653671709000337746370605284857443460535627360096421492338562602757923683647554652800494344410606059 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1368693308717613813377485159004129875930172943372229241675653671709000337746370605284857443460535627360096421492338562602757923683647554652800494344410606059 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G033082P03AtanSeries.hi) = q11EdgeS001G033082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G033082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ba301e6c53fe6eff : q11EdgeS001G033082P03AtanPositive.lo = N3.frac (539357454370724148883589070981284716585912724656307921455778268936766617195321035576899684326082614565712927165697353329512319032760801839223715472950296830075468011038721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G033082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cd70362dbfd91531 : q11EdgeS001G033082P03AtanPositive.hi = N3.frac (539357454371051640315447640060288071116189081698483806365366001710462762685383501441426606131936054792623533652650582998319976523872443295837335782303712311819391149774847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G033082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P03AtanPositive_exact : atanP q11EdgeS001G033082P03AtanMagnitude = q11EdgeS001G033082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G033082P03AtanMagnitude q11EdgeS001G033082P03AtanReduced q11EdgeS001G033082P03AtanShifted q11EdgeS001G033082P03AtanPositive
    q11EdgeS001G033082P03AtanReduced_exact q11EdgeS001G033082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P03AtanMagnitude = N3.frac (2223663977281569127551) (161541148512500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (161541148512500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 161541148512499999999 rfl
  have hInt7 : (1 : Int) * 161541148512500000000 < (2223663977281569127551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2062122828769069127550 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G033082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G033082P03AtanShifted.lo = N3.frac (1368693308700443830689226535631795096675456118411301697367283477880406171280039505159318187475597862199264432946810100708446492653030130827406840314892277269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_799a512c4a1444f4
  have hBridge24 : q11EdgeS001G033082P03AtanShifted.hi = N3.frac (1368693308717613813377485159004129875930172943372229241675653671709000337746370605284857443460535627360096421492338562602757923683647554652800494344410606059) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a1dc8f9daec92c7d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1368693308717613813377485159004129875930172943372229241675653671709000337746370605284857443460535627360096421492338562602757923683647554652800494344410606059 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (539357454370724148883589070981284716585912724656307921455778268936766617195321035576899684326082614565712927165697353329512319032760801839223715472950296830075468011038721 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G033082P03AtanShifted.hi) = N3.frac (539357454370724148883589070981284716585912724656307921455778268936766617195321035576899684326082614565712927165697353329512319032760801839223715472950296830075468011038721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1368693308700443830689226535631795096675456118411301697367283477880406171280039505159318187475597862199264432946810100708446492653030130827406840314892277269 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (539357454371051640315447640060288071116189081698483806365366001710462762685383501441426606131936054792623533652650582998319976523872443295837335782303712311819391149774847 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G033082P03AtanShifted.lo) = N3.frac (539357454371051640315447640060288071116189081698483806365366001710462762685383501441426606131936054792623533652650582998319976523872443295837335782303712311819391149774847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G033082P03AtanPositive.lo = N3.frac (539357454370724148883589070981284716585912724656307921455778268936766617195321035576899684326082614565712927165697353329512319032760801839223715472950296830075468011038721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ba301e6c53fe6eff
  have hBridge46 : q11EdgeS001G033082P03AtanPositive.hi = N3.frac (539357454371051640315447640060288071116189081698483806365366001710462762685383501441426606131936054792623533652650582998319976523872443295837335782303712311819391149774847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cd70362dbfd91531
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (539357454370724148883589070981284716585912724656307921455778268936766617195321035576899684326082614565712927165697353329512319032760801839223715472950296830075468011038721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (539357454370724148883589070981284716585912724656307921455778268936766617195321035576899684326082614565712927165697353329512319032760801839223715472950296830075468011038721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G033082P03AtanShifted.hi) = q11EdgeS001G033082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (539357454371051640315447640060288071116189081698483806365366001710462762685383501441426606131936054792623533652650582998319976523872443295837335782303712311819391149774847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (539357454371051640315447640060288071116189081698483806365366001710462762685383501441426606131936054792623533652650582998319976523872443295837335782303712311819391149774847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G033082P03AtanShifted.lo) = q11EdgeS001G033082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G033082P03AtanValue_exact : atanI q11EdgeS001G033082P03AtanArgument = q11EdgeS001G033082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G033082P03AtanArgument q11EdgeS001G033082P03AtanMagnitude q11EdgeS001G033082P03AtanPositive q11EdgeS001G033082P03AtanValue
    q11EdgeS001G033082P03AtanMagnitude_exact q11EdgeS001G033082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P03AtanArgument = N3.frac (2223663977281569127551) (161541148512500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (161541148512500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 161541148512499999999 rfl
  have hInt7 : (0 : Int) * 161541148512500000000 ≤ (2223663977281569127551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2223663977281569127551 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G033082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G033082P03AtanPositive.lo = N3.frac (539357454370724148883589070981284716585912724656307921455778268936766617195321035576899684326082614565712927165697353329512319032760801839223715472950296830075468011038721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ba301e6c53fe6eff
  have hBridge10 : q11EdgeS001G033082P03AtanPositive.hi = N3.frac (539357454371051640315447640060288071116189081698483806365366001710462762685383501441426606131936054792623533652650582998319976523872443295837335782303712311819391149774847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cd70362dbfd91531
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1647373352648 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (539357454370724148883589070981284716585912724656307921455778268936766617195321035576899684326082614565712927165697353329512319032760801839223715472950296830075468011038721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 249832948152109189649265393660201523072009128558881211927640556345550056016505282873827487882229822932896130094128736291595195113276478093026330456321105742201263275114496 rfl
  have hInt13 : (539357454370724148883589070981284716585912724656307921455778268936766617195321035576899684326082614565712927165697353329512319032760801839223715472950296830075468011038721 : Int) * 1099511627776 < ((1647373352648 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 110152110277289517710949767212843408108651615982158469327913300285041611119843753563469634453757366419793544433522492708917967291775786384725582447154094257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G033082P03AtanPositive.lo) = N3.frac (1647373352648) 1099511627776 := root129_rdn_cert (1647373352648 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1647373352650 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (539357454371051640315447640060288071116189081698483806365366001710462762685383501441426606131936054792623533652650582998319976523872443295837335782303712311819391149774847 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 249928527048218755358169716135737798461516285851884181760039063510461463506587137365115874326242371689536915497562368396723182412749560644860951950346047210190240871350271 rfl
  have hInt17 : (539357454371051640315447640060288071116189081698483806365366001710462762685383501441426606131936054792623533652650582998319976523872443295837335782303712311819391149774847 : Int) * 1099511627776 ≤ (1647373352650 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 110056531381179952002045444737307132719144458689155499495514793120130203629761899072181248009744817663152759030088860603789979992302703832890960953129152789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G033082P03AtanPositive.hi) = N3.frac (1647373352650) 1099511627776 := root129_rup_cert (1647373352650 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G033082P03AtanValue.lo = N3.frac (205921669081) (137438953472) := rfl
  have hBridge20 : q11EdgeS001G033082P03AtanValue.hi = N3.frac (823686676325) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1647373352648 : Int) * 137438953472 = (205921669081 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G033082P03AtanPositive.lo) = q11EdgeS001G033082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1647373352650 : Int) * 549755813888 = (823686676325 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G033082P03AtanPositive.hi) = q11EdgeS001G033082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G033082P03 : EV := ⟨⟨((-307758373053 : Rat) / 549755813888), ((-615516746099 : Rat) / 1099511627776)⟩, ⟨((1265460576727 : Rat) / 2199023255552), ((1265460576733 : Rat) / 2199023255552)⟩, ⟨((205921669081 : Rat) / 137438953472), ((823686676325 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G033082P03AtU_exact : edge q11EdgeS001G033082P03U q11EdgeS001G033082Y = q11EdgeS001G033082P03 := by
  refine q11Edge082_exact q11EdgeS001G033082P03U q11EdgeS001G033082Y q11EdgeS001G033082P03LogArgument q11EdgeS001G033082P03AtanArgument q11EdgeS001G033082P03LogValue q11EdgeS001G033082P03AtanValue q11EdgeS001G033082P03
    q11EdgeS001G033082P03LogArgument_exact q11EdgeS001G033082P03AtanArgument_exact q11EdgeS001G033082P03LogValue_exact q11EdgeS001G033082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P03U = N3.frac (2223663977281569127551) (1253980937459276151250) := rfl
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
  have hInt17 : 0 < (1253980937459276151250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1253980937459276151249 rfl
  have hInt18 : (0 : Int) * 1253980937459276151250 ≤ (2223663977281569127551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2223663977281569127551 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G033082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003184749967420921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003184749967420920 rfl
  have hInt22 : (0 : Int) * 1003184749967420921 ≤ (129232918810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129232918810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G033082P03LogValue.lo = N3.frac (1265460576727) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G033082P03LogValue.hi = N3.frac (1265460576733) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1265460576727 : Int) * (2199023255552 : Int) = (1265460576727 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P03LogValue.lo) = N3.frac (1265460576727) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1265460576733 : Int) * (2199023255552 : Int) = (1265460576733 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P03LogValue.hi) = N3.frac (1265460576733) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G033082P03AtanValue.lo = N3.frac (205921669081) (137438953472) := rfl
  have hBridge37 : q11EdgeS001G033082P03AtanValue.hi = N3.frac (823686676325) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1265460576727 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-933562678825 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P03LogValue.lo) - (1 : Rat)) = N3.frac (-933562678825) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1253980937459276151250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (110301329739673853981726710169600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2223663977281569127551 : Int) * (-933562678825 : Int) * (110301329739673853981726710169600 : Int) = (-83037187977505424640637186872303 : Int) * 1253980937459276151250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G033082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P03LogValue.lo) - (1 : Rat))) = N3.frac (-83037187977505424640637186872303) (110301329739673853981726710169600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003184749967420921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1077161423239002480290299904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (129232918810000000 : Int) * (205921669081 : Int) * (1077161423239002480290299904 : Int) = (207905143293473127450078125 : Int) * 1003184749967420921 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS001G033082Y * q11EdgeS001G033082P03AtanValue.lo) = N3.frac (207905143293473127450078125) (1077161423239002480290299904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (110301329739673853981726710169600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1077161423239002480290299904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (110301329739673853981726710169600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-83037187977505424640637186872303 : Int) * 1077161423239002480290299904 + (207905143293473127450078125 : Int) * 110301329739673853981726710169600) * (110301329739673853981726710169600 : Int) = (-61747701304253776389749186872303 : Int) * 110301329739673853981726710169600 * 1077161423239002480290299904 := rfl
  have hBridge57 : ((q11EdgeS001G033082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082P03AtanValue.lo)) = N3.frac (-61747701304253776389749186872303) (110301329739673853981726710169600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1265460576733 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-933562678819 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P03LogValue.hi) - (1 : Rat)) = N3.frac (-933562678819) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1253980937459276151250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2757533243491846349543167754240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2223663977281569127551 : Int) * (-933562678819 : Int) * (2757533243491846349543167754240000 : Int) = (-2075929699424293632152240257042269 : Int) * 1253980937459276151250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G033082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P03LogValue.hi) - (1 : Rat))) = N3.frac (-2075929699424293632152240257042269) (2757533243491846349543167754240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003184749967420921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4308645692956009921161199616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (129232918810000000 : Int) * (823686676325 : Int) * (4308645692956009921161199616 : Int) = (831620573174902141978515625 : Int) * 1003184749967420921 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G033082Y * q11EdgeS001G033082P03AtanValue.hi) = N3.frac (831620573174902141978515625) (4308645692956009921161199616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2757533243491846349543167754240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4308645692956009921161199616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2757533243491846349543167754240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2075929699424293632152240257042269 : Int) * 4308645692956009921161199616 + (831620573174902141978515625 : Int) * 2757533243491846349543167754240000) * (2757533243491846349543167754240000 : Int) = (-1543692532592356261285990257042269 : Int) * 2757533243491846349543167754240000 * 4308645692956009921161199616 := rfl
  have hBridge77 : ((q11EdgeS001G033082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082P03AtanValue.hi)) = N3.frac (-1543692532592356261285990257042269) (2757533243491846349543167754240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (110301329739673853981726710169600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-615516746106 : Int) * 110301329739673853981726710169600 ≤ (-61747701304253776389749186872303 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62710745228751568602049619689472 rfl
  have hInt80 : (-61747701304253776389749186872303 : Int) * 1099511627776 < ((-615516746106 : Int)+1) * 110301329739673853981726710169600 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47590584510922285379677090480127 rfl
  have hBridge81 : (rdn ((q11EdgeS001G033082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082P03AtanValue.lo))) = N3.frac (-615516746106) 1099511627776 := root129_rdn_cert (-615516746106 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2757533243491846349543167754240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-615516746099 : Int)-1) * 2757533243491846349543167754240000 < (-1543692532592356261285990257042269 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 402701050109118991627443037536255 rfl
  have hInt84 : (-1543692532592356261285990257042269 : Int) * 1099511627776 ≤ (-615516746099 : Int) * 2757533243491846349543167754240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2354832193382727357915724716703744 rfl
  have hBridge85 : (rup ((q11EdgeS001G033082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082P03AtanValue.hi))) = N3.frac (-615516746099) 1099511627776 := root129_rup_cert (-615516746099 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G033082P03.g.lo = N3.frac (-307758373053) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-615516746106 : Int) * 549755813888 = (-307758373053 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G033082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082P03AtanValue.lo))) = q11EdgeS001G033082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G033082P03.g.hi = N3.frac (-615516746099) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-615516746099 : Int) * 1099511627776 = (-615516746099 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G033082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082P03AtanValue.hi))) = q11EdgeS001G033082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G033082P03.l.lo = N3.frac (1265460576727) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1265460576727 : Int) * 2199023255552 = (1265460576727 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P03LogValue.lo) = q11EdgeS001G033082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G033082P03.l.hi = N3.frac (1265460576733) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1265460576733 : Int) * 2199023255552 = (1265460576733 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P03LogValue.hi) = q11EdgeS001G033082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G033082P03.a.lo = N3.frac (205921669081) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (205921669081 : Int) * 137438953472 = (205921669081 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS001G033082P03AtanValue.lo = q11EdgeS001G033082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G033082P03.a.hi = N3.frac (823686676325) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (823686676325 : Int) * 549755813888 = (823686676325 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G033082P03AtanValue.hi = q11EdgeS001G033082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G033082P03_exact : edge (q11EdgeS001G033082X - pinnedEdge 3) q11EdgeS001G033082Y = q11EdgeS001G033082P03 := by
  rw [q11EdgeS001G033082P03U_exact]
  exact q11EdgeS001G033082P03AtU_exact

end Li2Lean.P0.Q11Data
end
