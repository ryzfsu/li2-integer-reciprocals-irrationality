/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G035.Coordinates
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
def q11EdgeS002G035082P01U : Rat := ((5068141786332281910463 : Rat) / 2519722417493751122500)
def q11EdgeS002G035082P01LogArgument : Rat := ((25944626990314824120164918081856941148874369 : Rat) / 6349001061220553432808116335970010006250000)
def q11EdgeS002G035082P01AtanArgument : Rat := ((724020255190325987209 : Rat) / 72641954475000000000)
theorem q11EdgeS002G035082P01U_exact : q11EdgeS002G035082X - pinnedEdge 1 = q11EdgeS002G035082P01U := by
  have hBridge1 : q11EdgeS002G035082X = N3.frac (12026075385784877162801) (5039444834987502245000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2519722417493751122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12026075385784877162801 : Int) * 32 - (12 : Int) * 5039444834987502245000) * (2519722417493751122500 : Int) = (5068141786332281910463 : Int) * 5039444834987502245000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G035082X - pinnedEdge 1) = N3.frac (5068141786332281910463) (2519722417493751122500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G035082P01U = N3.frac (5068141786332281910463) (2519722417493751122500) := rfl
  have hInt9 : (2519722417493751122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2519722417493751122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5068141786332281910463 : Int) * 2519722417493751122500 = (5068141786332281910463 : Int) * 2519722417493751122500 := rfl
  have hBridge12 : (q11EdgeS002G035082X - pinnedEdge 1) = q11EdgeS002G035082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G035082P01LogArgument_exact : q11EdgeS002G035082P01U ^ 2 + q11EdgeS002G035082Y ^ 2 = q11EdgeS002G035082P01LogArgument := by
  have hBridge1 : q11EdgeS002G035082P01U = N3.frac (5068141786332281910463) (2519722417493751122500) := rfl
  have hInt2 : (2519722417493751122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2519722417493751122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6349001061220553432808116335970010006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5068141786332281910463 : Int) * (5068141786332281910463 : Int) * (6349001061220553432808116335970010006250000 : Int) = (25686061166367373466409293081856941148874369 : Int) * 2519722417493751122500 * 2519722417493751122500 := rfl
  have hBridge6 : (q11EdgeS002G035082P01U * q11EdgeS002G035082P01U) = N3.frac (25686061166367373466409293081856941148874369) (6349001061220553432808116335970010006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P01U ^ 2) = (q11EdgeS002G035082P01U * q11EdgeS002G035082P01U) := pow_two q11EdgeS002G035082P01U
  have hBridge8 : (q11EdgeS002G035082P01U ^ 2) = N3.frac (25686061166367373466409293081856941148874369) (6349001061220553432808116335970010006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082Y = N3.frac (203397472530000000) (1007888966997500449) := rfl
  have hInt10 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1015840169795288549249298613755201601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (203397472530000000 : Int) * (203397472530000000 : Int) * (1015840169795288549249298613755201601 : Int) = (41370531831592104600900000000000000 : Int) * 1007888966997500449 * 1007888966997500449 := rfl
  have hBridge14 : (q11EdgeS002G035082Y * q11EdgeS002G035082Y) = N3.frac (41370531831592104600900000000000000) (1015840169795288549249298613755201601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G035082Y ^ 2) = (q11EdgeS002G035082Y * q11EdgeS002G035082Y) := pow_two q11EdgeS002G035082Y
  have hBridge16 : (q11EdgeS002G035082Y ^ 2) = N3.frac (41370531831592104600900000000000000) (1015840169795288549249298613755201601) := hBridge15.trans hBridge14
  have hInt17 : (6349001061220553432808116335970010006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1015840169795288549249298613755201601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6349001061220553432808116335970010006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25686061166367373466409293081856941148874369 : Int) * 1015840169795288549249298613755201601 + (41370531831592104600900000000000000 : Int) * 6349001061220553432808116335970010006250000) * (6349001061220553432808116335970010006250000 : Int) = (25944626990314824120164918081856941148874369 : Int) * 6349001061220553432808116335970010006250000 * 1015840169795288549249298613755201601 := rfl
  have hBridge21 : ((q11EdgeS002G035082P01U ^ 2) + (q11EdgeS002G035082Y ^ 2)) = N3.frac (25944626990314824120164918081856941148874369) (6349001061220553432808116335970010006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G035082P01LogArgument = N3.frac (25944626990314824120164918081856941148874369) (6349001061220553432808116335970010006250000) := rfl
  have hInt23 : (6349001061220553432808116335970010006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6349001061220553432808116335970010006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25944626990314824120164918081856941148874369 : Int) * 6349001061220553432808116335970010006250000 = (25944626990314824120164918081856941148874369 : Int) * 6349001061220553432808116335970010006250000 := rfl
  have hBridge26 : ((q11EdgeS002G035082P01U ^ 2) + (q11EdgeS002G035082Y ^ 2)) = q11EdgeS002G035082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G035082P01AtanArgument_exact : q11EdgeS002G035082P01U / q11EdgeS002G035082Y = q11EdgeS002G035082P01AtanArgument := by
  have hBridge1 : q11EdgeS002G035082P01U = N3.frac (5068141786332281910463) (2519722417493751122500) := rfl
  have hBridge2 : q11EdgeS002G035082Y = N3.frac (203397472530000000) (1007888966997500449) := rfl
  have hInt3 : (2519722417493751122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (72641954475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (203397472530000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5068141786332281910463 : Int) * 1007888966997500449 * (72641954475000000000 : Int) = (724020255190325987209 : Int) * 2519722417493751122500 * (203397472530000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G035082P01U / q11EdgeS002G035082Y) = N3.frac (724020255190325987209) (72641954475000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G035082P01AtanArgument = N3.frac (724020255190325987209) (72641954475000000000) := rfl
  have hInt10 : (72641954475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (72641954475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (724020255190325987209 : Int) * 72641954475000000000 = (724020255190325987209 : Int) * 72641954475000000000 := rfl
  have hBridge13 : (q11EdgeS002G035082P01U / q11EdgeS002G035082Y) = q11EdgeS002G035082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G035082P01LogK : Int := 2
def q11EdgeS002G035082P01LogDown : Rat := ((561632034297 : Rat) / 549755813888)
def q11EdgeS002G035082P01LogUp : Rat := ((1123264068595 : Rat) / 1099511627776)
def q11EdgeS002G035082P01LogY : Rat := ((11876220409 : Rat) / 1111387848185)
theorem q11EdgeS002G035082P01LogK_exact : logRed q11EdgeS002G035082P01LogArgument = q11EdgeS002G035082P01LogK := by
  have hBridge1 : q11EdgeS002G035082P01LogArgument = N3.frac (25944626990314824120164918081856941148874369) (6349001061220553432808116335970010006250000) := rfl
  have hInt2 : (6349001061220553432808116335970010006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1226631229572977210346217531389973762284271 : Int) * 25944626990314824120164918081856941148874369 + (5012519197756139024803165802433040187374055 : Int) * 6349001061220553432808116335970010006250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G035082P01LogArgument.num = (25944626990314824120164918081856941148874369 : Int) ∧ q11EdgeS002G035082P01LogArgument.den = (6349001061220553432808116335970010006250000 : Nat) := N3.canonical hInt2 (-1226631229572977210346217531389973762284271) (5012519197756139024803165802433040187374055) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 25944626990314824120164918081856941148874369 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (25944626990314824120164918081856941148874369 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 25944626990314824120164918081856941148874369 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6349001061220553432808116335970010006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6349001061220553432808116335970010006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6349001061220553432808116335970010006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6349001061220553432808116335970010006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25944626990314824120164918081856941148874369 : Int) * 1 * (25396004244882213731232465343880040025000000 : Int) = (25944626990314824120164918081856941148874369 : Int) * 6349001061220553432808116335970010006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G035082P01LogArgument / pow2z (2 : Int)) = N3.frac (25944626990314824120164918081856941148874369) (25396004244882213731232465343880040025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25396004244882213731232465343880040025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25396004244882213731232465343880040024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (25944626990314824120164918081856941148874369 : Int) * 3 ≤ (4 : Int) * 25396004244882213731232465343880040025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23750136008584382564435107129949336653376893 rfl
  have hBridge42 : (q11EdgeS002G035082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25396004244882213731232465343880040025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25396004244882213731232465343880040024999999 rfl
  have hInt45 : (2 : Int) * 25396004244882213731232465343880040025000000 ≤ (25944626990314824120164918081856941148874369 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27041872481180044898029823557810743396623107 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G035082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G035082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G035082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25944626990314824120164918081856941148874369 : Int) - (Nat.log2 6349001061220553432808116335970010006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G035082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G035082P01LogDown_exact : rdn (q11EdgeS002G035082P01LogArgument / pow2z q11EdgeS002G035082P01LogK) = q11EdgeS002G035082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G035082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G035082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G035082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P01LogArgument = N3.frac (25944626990314824120164918081856941148874369) (6349001061220553432808116335970010006250000) := rfl
  have hInt10 : (6349001061220553432808116335970010006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25944626990314824120164918081856941148874369 : Int) * 1 * (25396004244882213731232465343880040025000000 : Int) = (25944626990314824120164918081856941148874369 : Int) * 6349001061220553432808116335970010006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P01LogArgument / pow2z q11EdgeS002G035082P01LogK) = N3.frac (25944626990314824120164918081856941148874369) (25396004244882213731232465343880040025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25396004244882213731232465343880040025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1123264068594 : Int) * 25396004244882213731232465343880040025000000 ≤ (25944626990314824120164918081856941148874369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25305957016003473564423898614027534464873344 rfl
  have hInt18 : (25944626990314824120164918081856941148874369 : Int) * 1099511627776 < ((1123264068594 : Int)+1) * 25396004244882213731232465343880040025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90047228878740166808566729852505560126655 rfl
  have hBridge19 : (rdn (q11EdgeS002G035082P01LogArgument / pow2z q11EdgeS002G035082P01LogK)) = N3.frac (1123264068594) 1099511627776 := root129_rdn_cert (1123264068594 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G035082P01LogDown = N3.frac (561632034297) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1123264068594 : Int) * 549755813888 = (561632034297 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G035082P01LogArgument / pow2z q11EdgeS002G035082P01LogK)) = q11EdgeS002G035082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G035082P01LogUp_exact : rup (q11EdgeS002G035082P01LogArgument / pow2z q11EdgeS002G035082P01LogK) = q11EdgeS002G035082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G035082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G035082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G035082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P01LogArgument = N3.frac (25944626990314824120164918081856941148874369) (6349001061220553432808116335970010006250000) := rfl
  have hInt10 : (6349001061220553432808116335970010006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25944626990314824120164918081856941148874369 : Int) * 1 * (25396004244882213731232465343880040025000000 : Int) = (25944626990314824120164918081856941148874369 : Int) * 6349001061220553432808116335970010006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P01LogArgument / pow2z q11EdgeS002G035082P01LogK) = N3.frac (25944626990314824120164918081856941148874369) (25396004244882213731232465343880040025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25396004244882213731232465343880040025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1123264068595 : Int)-1) * 25396004244882213731232465343880040025000000 < (25944626990314824120164918081856941148874369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25305957016003473564423898614027534464873343 rfl
  have hInt18 : (25944626990314824120164918081856941148874369 : Int) * 1099511627776 ≤ (1123264068595 : Int) * 25396004244882213731232465343880040025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90047228878740166808566729852505560126656 rfl
  have hBridge19 : (rup (q11EdgeS002G035082P01LogArgument / pow2z q11EdgeS002G035082P01LogK)) = N3.frac (1123264068595) 1099511627776 := root129_rup_cert (1123264068595 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G035082P01LogUp = N3.frac (1123264068595) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1123264068595 : Int) * 1099511627776 = (1123264068595 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G035082P01LogArgument / pow2z q11EdgeS002G035082P01LogK)) = q11EdgeS002G035082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G035082P01LogY_exact : logCoordinate q11EdgeS002G035082P01LogDown = q11EdgeS002G035082P01LogY := by
  have hBridge1 : q11EdgeS002G035082P01LogDown = N3.frac (561632034297) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((561632034297 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (11876220409 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G035082P01LogDown - (1 : Rat)) = N3.frac (11876220409) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((561632034297 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1111387848185 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G035082P01LogDown + (1 : Rat)) = N3.frac (1111387848185) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1111387848185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1111387848185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11876220409 : Int) * 549755813888 * (1111387848185 : Int) = (11876220409 : Int) * 549755813888 * (1111387848185 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G035082P01LogDown - (1 : Rat)) / (q11EdgeS002G035082P01LogDown + (1 : Rat))) = N3.frac (11876220409) (1111387848185) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G035082P01LogDown = ((q11EdgeS002G035082P01LogDown - (1 : Rat)) / (q11EdgeS002G035082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G035082P01LogDown = N3.frac (11876220409) (1111387848185) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G035082P01LogY = N3.frac (11876220409) (1111387848185) := rfl
  have hInt23 : (1111387848185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1111387848185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11876220409 : Int) * 1111387848185 = (11876220409 : Int) * 1111387848185 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G035082P01LogDown = q11EdgeS002G035082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G035082P01LogH0 : Rat := ((1992536131572377773285061113334711003073679650133221976887575927567666109318730180844282166145758345897991418646366235334588 : Rat) / 1992460287195802911840414339833706835331692612790757589468352952740741817651501584400206488296033469769220673842044501953125)
def q11EdgeS002G035082P01LogH1 : Rat := ((537733245729054779697908706191373518071911037217168702202118954909138788640510466939011745966934023 : Rat) / 1613089209706477673839593463410236039092577164153984102596911706595735402920451826356767119708203125)
def q11EdgeS002G035082P01LogH2 : Rat := ((261211635438925751045721715092635340439710452049597303616903663198871549408 : Rat) / 1305951649422139559040357145331435622312711065144312450065290025058422453125)
def q11EdgeS002G035082P01LogH3 : Rat := ((151055430732852386549403511895205554071990778169743 : Rat) / 1057294103987433114433919298357528061848620741983125)
def q11EdgeS002G035082P01LogH4 : Rat := ((13588281841526959018882004 : Rat) / 122283111960235176171628275)
def q11EdgeS002G035082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G035082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G035082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G035082P01LogP1 : Rat := ((141044611203148127281 : Rat) / 1235182949093284607794225)
def q11EdgeS002G035082P01LogP2 : Rat := ((19893582349447218216723426999777376452961 : Rat) / 1525676917730783714911860459390372383619943350625)
def q11EdgeS002G035082P01LogP3 : Rat := ((2805882587915592957610427962052809739333730473501373537329041 : Rat) / 1884490114606261989957225317938579541576783643786886652330865837025140625)
def q11EdgeS002G035082P01LogP4 : Rat := ((395754618694237902645920852088491768389323044783692148905673995937696225845667521 : Rat) / 2327690057296504579855113222814193418604007451881650941698285290902937089351301336734151687890625)
def q11EdgeS002G035082P01LogP5 : Rat := ((55819056325578922570690440787617874984699065844926408549298820228858210200413311368788318418515740401 : Rat) / 2875123069546613148398866291246330209713842154099217300820134130939021381892498678788176750787927084804070236424306640625)
def q11EdgeS002G035082P01LogP6 : Rat := ((7872977097167905242916168360709562179036500650343423373209836273989400527028752776328041809436981443066621269084301979681 : Rat) / 3551302992048722449504270389518414782873683031991283622833988604182870420495835899763666817903813917809592960174847044581221916867288301025390625)
theorem q11EdgeS002G035082P01LogH6_exact : hsum (q11EdgeS002G035082P01LogY ^ 2) 6 0 = q11EdgeS002G035082P01LogH6 := by
  have hBridge1 : q11EdgeS002G035082P01LogY = N3.frac (11876220409) (1111387848185) := rfl
  have hInt2 : (1111387848185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1111387848185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1235182949093284607794225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11876220409 : Int) * (11876220409 : Int) * (1235182949093284607794225 : Int) = (141044611203148127281 : Int) * 1111387848185 * 1111387848185 := rfl
  have hBridge6 : (q11EdgeS002G035082P01LogY * q11EdgeS002G035082P01LogY) = N3.frac (141044611203148127281) (1235182949093284607794225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P01LogY ^ 2) = (q11EdgeS002G035082P01LogY * q11EdgeS002G035082P01LogY) := pow_two q11EdgeS002G035082P01LogY
  have hBridge8 : (q11EdgeS002G035082P01LogY ^ 2) = N3.frac (141044611203148127281) (1235182949093284607794225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G035082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G035082P01LogH5_exact : hsum (q11EdgeS002G035082P01LogY ^ 2) 5 1 = q11EdgeS002G035082P01LogH5 := by
  have hBridge1 : q11EdgeS002G035082P01LogY = N3.frac (11876220409) (1111387848185) := rfl
  have hInt2 : (1111387848185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1111387848185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1235182949093284607794225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11876220409 : Int) * (11876220409 : Int) * (1235182949093284607794225 : Int) = (141044611203148127281 : Int) * 1111387848185 * 1111387848185 := rfl
  have hBridge6 : (q11EdgeS002G035082P01LogY * q11EdgeS002G035082P01LogY) = N3.frac (141044611203148127281) (1235182949093284607794225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P01LogY ^ 2) = (q11EdgeS002G035082P01LogY * q11EdgeS002G035082P01LogY) := pow_two q11EdgeS002G035082P01LogY
  have hBridge8 : (q11EdgeS002G035082P01LogY ^ 2) = N3.frac (141044611203148127281) (1235182949093284607794225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1235182949093284607794225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (141044611203148127281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1235182949093284607794225 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G035082P01LogY ^ 2) * q11EdgeS002G035082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G035082P01LogY ^ 2) * q11EdgeS002G035082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G035082P01LogY ^ 2) * q11EdgeS002G035082P01LogH6)) = q11EdgeS002G035082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082P01LogY ^ 2) 5 0 q11EdgeS002G035082P01LogH6 q11EdgeS002G035082P01LogH5 q11EdgeS002G035082P01LogH6_exact hBridge32
theorem q11EdgeS002G035082P01LogH4_exact : hsum (q11EdgeS002G035082P01LogY ^ 2) 4 2 = q11EdgeS002G035082P01LogH4 := by
  have hBridge1 : q11EdgeS002G035082P01LogY = N3.frac (11876220409) (1111387848185) := rfl
  have hInt2 : (1111387848185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1111387848185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1235182949093284607794225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11876220409 : Int) * (11876220409 : Int) * (1235182949093284607794225 : Int) = (141044611203148127281 : Int) * 1111387848185 * 1111387848185 := rfl
  have hBridge6 : (q11EdgeS002G035082P01LogY * q11EdgeS002G035082P01LogY) = N3.frac (141044611203148127281) (1235182949093284607794225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P01LogY ^ 2) = (q11EdgeS002G035082P01LogY * q11EdgeS002G035082P01LogY) := pow_two q11EdgeS002G035082P01LogY
  have hBridge8 : (q11EdgeS002G035082P01LogY ^ 2) = N3.frac (141044611203148127281) (1235182949093284607794225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P01LogH4 = N3.frac (13588281841526959018882004) (122283111960235176171628275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1235182949093284607794225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13587012440026130685736475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (141044611203148127281 : Int) * (1 : Int) * (13587012440026130685736475 : Int) = (141044611203148127281 : Int) * 1235182949093284607794225 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G035082P01LogY ^ 2) * q11EdgeS002G035082P01LogH5) = N3.frac (141044611203148127281) (13587012440026130685736475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13587012440026130685736475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (122283111960235176171628275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13587012440026130685736475 + (141044611203148127281 : Int) * 9) * (122283111960235176171628275 : Int) = (13588281841526959018882004 : Int) * 9 * 13587012440026130685736475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G035082P01LogY ^ 2) * q11EdgeS002G035082P01LogH5)) = N3.frac (13588281841526959018882004) (122283111960235176171628275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (122283111960235176171628275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (122283111960235176171628275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13588281841526959018882004 : Int) * 122283111960235176171628275 = (13588281841526959018882004 : Int) * 122283111960235176171628275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G035082P01LogY ^ 2) * q11EdgeS002G035082P01LogH5)) = q11EdgeS002G035082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082P01LogY ^ 2) 4 1 q11EdgeS002G035082P01LogH5 q11EdgeS002G035082P01LogH4 q11EdgeS002G035082P01LogH5_exact hBridge32
theorem q11EdgeS002G035082P01LogH3_exact : hsum (q11EdgeS002G035082P01LogY ^ 2) 3 3 = q11EdgeS002G035082P01LogH3 := by
  have hBridge1 : q11EdgeS002G035082P01LogY = N3.frac (11876220409) (1111387848185) := rfl
  have hInt2 : (1111387848185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1111387848185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1235182949093284607794225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11876220409 : Int) * (11876220409 : Int) * (1235182949093284607794225 : Int) = (141044611203148127281 : Int) * 1111387848185 * 1111387848185 := rfl
  have hBridge6 : (q11EdgeS002G035082P01LogY * q11EdgeS002G035082P01LogY) = N3.frac (141044611203148127281) (1235182949093284607794225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P01LogY ^ 2) = (q11EdgeS002G035082P01LogY * q11EdgeS002G035082P01LogY) := pow_two q11EdgeS002G035082P01LogY
  have hBridge8 : (q11EdgeS002G035082P01LogY ^ 2) = N3.frac (141044611203148127281) (1235182949093284607794225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P01LogH3 = N3.frac (151055430732852386549403511895205554071990778169743) (1057294103987433114433919298357528061848620741983125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082P01LogH4 = N3.frac (13588281841526959018882004) (122283111960235176171628275) := rfl
  have hInt19 : (1235182949093284607794225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (122283111960235176171628275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (151042014855347587776274185479646865978374391711875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (141044611203148127281 : Int) * (13588281841526959018882004 : Int) * (151042014855347587776274185479646865978374391711875 : Int) = (1916553929256967589903773651241156230912351124 : Int) * 1235182949093284607794225 * 122283111960235176171628275 := rfl
  have hBridge23 : ((q11EdgeS002G035082P01LogY ^ 2) * q11EdgeS002G035082P01LogH4) = N3.frac (1916553929256967589903773651241156230912351124) (151042014855347587776274185479646865978374391711875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (151042014855347587776274185479646865978374391711875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1057294103987433114433919298357528061848620741983125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 151042014855347587776274185479646865978374391711875 + (1916553929256967589903773651241156230912351124 : Int) * 7) * (1057294103987433114433919298357528061848620741983125 : Int) = (151055430732852386549403511895205554071990778169743 : Int) * 7 * 151042014855347587776274185479646865978374391711875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G035082P01LogY ^ 2) * q11EdgeS002G035082P01LogH4)) = N3.frac (151055430732852386549403511895205554071990778169743) (1057294103987433114433919298357528061848620741983125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1057294103987433114433919298357528061848620741983125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1057294103987433114433919298357528061848620741983125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (151055430732852386549403511895205554071990778169743 : Int) * 1057294103987433114433919298357528061848620741983125 = (151055430732852386549403511895205554071990778169743 : Int) * 1057294103987433114433919298357528061848620741983125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G035082P01LogY ^ 2) * q11EdgeS002G035082P01LogH4)) = q11EdgeS002G035082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082P01LogY ^ 2) 3 2 q11EdgeS002G035082P01LogH4 q11EdgeS002G035082P01LogH3 q11EdgeS002G035082P01LogH4_exact hBridge32
theorem q11EdgeS002G035082P01LogH2_exact : hsum (q11EdgeS002G035082P01LogY ^ 2) 2 4 = q11EdgeS002G035082P01LogH2 := by
  have hBridge1 : q11EdgeS002G035082P01LogY = N3.frac (11876220409) (1111387848185) := rfl
  have hInt2 : (1111387848185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1111387848185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1235182949093284607794225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11876220409 : Int) * (11876220409 : Int) * (1235182949093284607794225 : Int) = (141044611203148127281 : Int) * 1111387848185 * 1111387848185 := rfl
  have hBridge6 : (q11EdgeS002G035082P01LogY * q11EdgeS002G035082P01LogY) = N3.frac (141044611203148127281) (1235182949093284607794225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P01LogY ^ 2) = (q11EdgeS002G035082P01LogY * q11EdgeS002G035082P01LogY) := pow_two q11EdgeS002G035082P01LogY
  have hBridge8 : (q11EdgeS002G035082P01LogY ^ 2) = N3.frac (141044611203148127281) (1235182949093284607794225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P01LogH2 = N3.frac (261211635438925751045721715092635340439710452049597303616903663198871549408) (1305951649422139559040357145331435622312711065144312450065290025058422453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082P01LogH3 = N3.frac (151055430732852386549403511895205554071990778169743) (1057294103987433114433919298357528061848620741983125) := rfl
  have hInt19 : (1235182949093284607794225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1057294103987433114433919298357528061848620741983125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1305951649422139559040357145331435622312711065144312450065290025058422453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (141044611203148127281 : Int) * (151055430732852386549403511895205554071990778169743 : Int) * (1305951649422139559040357145331435622312711065144312450065290025058422453125 : Int) = (21305554497839237650286026348215977168239020734813603845658187187058783 : Int) * 1235182949093284607794225 * 1057294103987433114433919298357528061848620741983125 := rfl
  have hBridge23 : ((q11EdgeS002G035082P01LogY ^ 2) * q11EdgeS002G035082P01LogH3) = N3.frac (21305554497839237650286026348215977168239020734813603845658187187058783) (1305951649422139559040357145331435622312711065144312450065290025058422453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1305951649422139559040357145331435622312711065144312450065290025058422453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1305951649422139559040357145331435622312711065144312450065290025058422453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1305951649422139559040357145331435622312711065144312450065290025058422453125 + (21305554497839237650286026348215977168239020734813603845658187187058783 : Int) * 5) * (1305951649422139559040357145331435622312711065144312450065290025058422453125 : Int) = (261211635438925751045721715092635340439710452049597303616903663198871549408 : Int) * 5 * 1305951649422139559040357145331435622312711065144312450065290025058422453125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G035082P01LogY ^ 2) * q11EdgeS002G035082P01LogH3)) = N3.frac (261211635438925751045721715092635340439710452049597303616903663198871549408) (1305951649422139559040357145331435622312711065144312450065290025058422453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1305951649422139559040357145331435622312711065144312450065290025058422453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1305951649422139559040357145331435622312711065144312450065290025058422453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (261211635438925751045721715092635340439710452049597303616903663198871549408 : Int) * 1305951649422139559040357145331435622312711065144312450065290025058422453125 = (261211635438925751045721715092635340439710452049597303616903663198871549408 : Int) * 1305951649422139559040357145331435622312711065144312450065290025058422453125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G035082P01LogY ^ 2) * q11EdgeS002G035082P01LogH3)) = q11EdgeS002G035082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082P01LogY ^ 2) 2 3 q11EdgeS002G035082P01LogH3 q11EdgeS002G035082P01LogH2 q11EdgeS002G035082P01LogH3_exact hBridge32
theorem q11EdgeS002G035082P01LogH1_exact : hsum (q11EdgeS002G035082P01LogY ^ 2) 1 5 = q11EdgeS002G035082P01LogH1 := by
  have hBridge1 : q11EdgeS002G035082P01LogY = N3.frac (11876220409) (1111387848185) := rfl
  have hInt2 : (1111387848185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1111387848185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1235182949093284607794225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11876220409 : Int) * (11876220409 : Int) * (1235182949093284607794225 : Int) = (141044611203148127281 : Int) * 1111387848185 * 1111387848185 := rfl
  have hBridge6 : (q11EdgeS002G035082P01LogY * q11EdgeS002G035082P01LogY) = N3.frac (141044611203148127281) (1235182949093284607794225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P01LogY ^ 2) = (q11EdgeS002G035082P01LogY * q11EdgeS002G035082P01LogY) := pow_two q11EdgeS002G035082P01LogY
  have hBridge8 : (q11EdgeS002G035082P01LogY ^ 2) = N3.frac (141044611203148127281) (1235182949093284607794225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P01LogH1 = N3.frac (537733245729054779697908706191373518071911037217168702202118954909138788640510466939011745966934023) (1613089209706477673839593463410236039092577164153984102596911706595735402920451826356767119708203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082P01LogH2 = N3.frac (261211635438925751045721715092635340439710452049597303616903663198871549408) (1305951649422139559040357145331435622312711065144312450065290025058422453125) := rfl
  have hInt19 : (1235182949093284607794225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1305951649422139559040357145331435622312711065144312450065290025058422453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1613089209706477673839593463410236039092577164153984102596911706595735402920451826356767119708203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (141044611203148127281 : Int) * (261211635438925751045721715092635340439710452049597303616903663198871549408 : Int) * (1613089209706477673839593463410236039092577164153984102596911706595735402920451826356767119708203125 : Int) = (36842493562221751377551721294838374385315832507334669815052710560321000359858153422706064199648 : Int) * 1235182949093284607794225 * 1305951649422139559040357145331435622312711065144312450065290025058422453125 := rfl
  have hBridge23 : ((q11EdgeS002G035082P01LogY ^ 2) * q11EdgeS002G035082P01LogH2) = N3.frac (36842493562221751377551721294838374385315832507334669815052710560321000359858153422706064199648) (1613089209706477673839593463410236039092577164153984102596911706595735402920451826356767119708203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1613089209706477673839593463410236039092577164153984102596911706595735402920451826356767119708203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1613089209706477673839593463410236039092577164153984102596911706595735402920451826356767119708203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1613089209706477673839593463410236039092577164153984102596911706595735402920451826356767119708203125 + (36842493562221751377551721294838374385315832507334669815052710560321000359858153422706064199648 : Int) * 3) * (1613089209706477673839593463410236039092577164153984102596911706595735402920451826356767119708203125 : Int) = (537733245729054779697908706191373518071911037217168702202118954909138788640510466939011745966934023 : Int) * 3 * 1613089209706477673839593463410236039092577164153984102596911706595735402920451826356767119708203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G035082P01LogY ^ 2) * q11EdgeS002G035082P01LogH2)) = N3.frac (537733245729054779697908706191373518071911037217168702202118954909138788640510466939011745966934023) (1613089209706477673839593463410236039092577164153984102596911706595735402920451826356767119708203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1613089209706477673839593463410236039092577164153984102596911706595735402920451826356767119708203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1613089209706477673839593463410236039092577164153984102596911706595735402920451826356767119708203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (537733245729054779697908706191373518071911037217168702202118954909138788640510466939011745966934023 : Int) * 1613089209706477673839593463410236039092577164153984102596911706595735402920451826356767119708203125 = (537733245729054779697908706191373518071911037217168702202118954909138788640510466939011745966934023 : Int) * 1613089209706477673839593463410236039092577164153984102596911706595735402920451826356767119708203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G035082P01LogY ^ 2) * q11EdgeS002G035082P01LogH2)) = q11EdgeS002G035082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082P01LogY ^ 2) 1 4 q11EdgeS002G035082P01LogH2 q11EdgeS002G035082P01LogH1 q11EdgeS002G035082P01LogH2_exact hBridge32
theorem q11EdgeS002G035082P01LogH0_exact : hsum (q11EdgeS002G035082P01LogY ^ 2) 0 6 = q11EdgeS002G035082P01LogH0 := by
  have hBridge1 : q11EdgeS002G035082P01LogY = N3.frac (11876220409) (1111387848185) := rfl
  have hInt2 : (1111387848185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1111387848185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1235182949093284607794225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11876220409 : Int) * (11876220409 : Int) * (1235182949093284607794225 : Int) = (141044611203148127281 : Int) * 1111387848185 * 1111387848185 := rfl
  have hBridge6 : (q11EdgeS002G035082P01LogY * q11EdgeS002G035082P01LogY) = N3.frac (141044611203148127281) (1235182949093284607794225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P01LogY ^ 2) = (q11EdgeS002G035082P01LogY * q11EdgeS002G035082P01LogY) := pow_two q11EdgeS002G035082P01LogY
  have hBridge8 : (q11EdgeS002G035082P01LogY ^ 2) = N3.frac (141044611203148127281) (1235182949093284607794225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P01LogH0 = N3.frac (1992536131572377773285061113334711003073679650133221976887575927567666109318730180844282166145758345897991418646366235334588) (1992460287195802911840414339833706835331692612790757589468352952740741817651501584400206488296033469769220673842044501953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082P01LogH1 = N3.frac (537733245729054779697908706191373518071911037217168702202118954909138788640510466939011745966934023) (1613089209706477673839593463410236039092577164153984102596911706595735402920451826356767119708203125) := rfl
  have hInt19 : (1235182949093284607794225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1613089209706477673839593463410236039092577164153984102596911706595735402920451826356767119708203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1992460287195802911840414339833706835331692612790757589468352952740741817651501584400206488296033469769220673842044501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (141044611203148127281 : Int) * (537733245729054779697908706191373518071911037217168702202118954909138788640510466939011745966934023 : Int) * (1992460287195802911840414339833706835331692612790757589468352952740741817651501584400206488296033469769220673842044501953125 : Int) = (75844376574861444646773501004167741987037342464387419222974826924291667228596444075677849724876128770744804321733381463 : Int) * 1235182949093284607794225 * 1613089209706477673839593463410236039092577164153984102596911706595735402920451826356767119708203125 := rfl
  have hBridge23 : ((q11EdgeS002G035082P01LogY ^ 2) * q11EdgeS002G035082P01LogH1) = N3.frac (75844376574861444646773501004167741987037342464387419222974826924291667228596444075677849724876128770744804321733381463) (1992460287195802911840414339833706835331692612790757589468352952740741817651501584400206488296033469769220673842044501953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1992460287195802911840414339833706835331692612790757589468352952740741817651501584400206488296033469769220673842044501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1992460287195802911840414339833706835331692612790757589468352952740741817651501584400206488296033469769220673842044501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1992460287195802911840414339833706835331692612790757589468352952740741817651501584400206488296033469769220673842044501953125 + (75844376574861444646773501004167741987037342464387419222974826924291667228596444075677849724876128770744804321733381463 : Int) * 1) * (1992460287195802911840414339833706835331692612790757589468352952740741817651501584400206488296033469769220673842044501953125 : Int) = (1992536131572377773285061113334711003073679650133221976887575927567666109318730180844282166145758345897991418646366235334588 : Int) * 1 * 1992460287195802911840414339833706835331692612790757589468352952740741817651501584400206488296033469769220673842044501953125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G035082P01LogY ^ 2) * q11EdgeS002G035082P01LogH1)) = N3.frac (1992536131572377773285061113334711003073679650133221976887575927567666109318730180844282166145758345897991418646366235334588) (1992460287195802911840414339833706835331692612790757589468352952740741817651501584400206488296033469769220673842044501953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1992460287195802911840414339833706835331692612790757589468352952740741817651501584400206488296033469769220673842044501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1992460287195802911840414339833706835331692612790757589468352952740741817651501584400206488296033469769220673842044501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1992536131572377773285061113334711003073679650133221976887575927567666109318730180844282166145758345897991418646366235334588 : Int) * 1992460287195802911840414339833706835331692612790757589468352952740741817651501584400206488296033469769220673842044501953125 = (1992536131572377773285061113334711003073679650133221976887575927567666109318730180844282166145758345897991418646366235334588 : Int) * 1992460287195802911840414339833706835331692612790757589468352952740741817651501584400206488296033469769220673842044501953125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G035082P01LogY ^ 2) * q11EdgeS002G035082P01LogH1)) = q11EdgeS002G035082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082P01LogY ^ 2) 0 5 q11EdgeS002G035082P01LogH1 q11EdgeS002G035082P01LogH0 q11EdgeS002G035082P01LogH1_exact hBridge32
theorem q11EdgeS002G035082P01LogP0_exact : (q11EdgeS002G035082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G035082P01LogP0 := by
  have hBridge1 : q11EdgeS002G035082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G035082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G035082P01LogP1_exact : (q11EdgeS002G035082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G035082P01LogP1 := by
  have hBridge1 : q11EdgeS002G035082P01LogP1 = N3.frac (141044611203148127281) (1235182949093284607794225) := rfl
  have hBridge2 : q11EdgeS002G035082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G035082P01LogY = N3.frac (11876220409) (1111387848185) := rfl
  have hInt4 : (1111387848185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1111387848185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1235182949093284607794225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11876220409 : Int) * (11876220409 : Int) * (1235182949093284607794225 : Int) = (141044611203148127281 : Int) * 1111387848185 * 1111387848185 := rfl
  have hBridge8 : (q11EdgeS002G035082P01LogY * q11EdgeS002G035082P01LogY) = N3.frac (141044611203148127281) (1235182949093284607794225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P01LogY ^ 2) = (q11EdgeS002G035082P01LogY * q11EdgeS002G035082P01LogY) := pow_two q11EdgeS002G035082P01LogY
  have hBridge10 : (q11EdgeS002G035082P01LogY ^ 2) = N3.frac (141044611203148127281) (1235182949093284607794225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1235182949093284607794225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1235182949093284607794225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (141044611203148127281 : Int) * (1235182949093284607794225 : Int) = (141044611203148127281 : Int) * 1 * 1235182949093284607794225 := rfl
  have hBridge15 : (q11EdgeS002G035082P01LogP0 * (q11EdgeS002G035082P01LogY ^ 2)) = N3.frac (141044611203148127281) (1235182949093284607794225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1235182949093284607794225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1235182949093284607794225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (141044611203148127281 : Int) * 1235182949093284607794225 = (141044611203148127281 : Int) * 1235182949093284607794225 := rfl
  have hBridge19 : (q11EdgeS002G035082P01LogP0 * (q11EdgeS002G035082P01LogY ^ 2)) = q11EdgeS002G035082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P01LogY ^ 2) 0 q11EdgeS002G035082P01LogP0 q11EdgeS002G035082P01LogP1 q11EdgeS002G035082P01LogP0_exact hBridge19
theorem q11EdgeS002G035082P01LogP2_exact : (q11EdgeS002G035082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G035082P01LogP2 := by
  have hBridge1 : q11EdgeS002G035082P01LogP2 = N3.frac (19893582349447218216723426999777376452961) (1525676917730783714911860459390372383619943350625) := rfl
  have hBridge2 : q11EdgeS002G035082P01LogP1 = N3.frac (141044611203148127281) (1235182949093284607794225) := rfl
  have hBridge3 : q11EdgeS002G035082P01LogY = N3.frac (11876220409) (1111387848185) := rfl
  have hInt4 : (1111387848185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1111387848185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1235182949093284607794225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11876220409 : Int) * (11876220409 : Int) * (1235182949093284607794225 : Int) = (141044611203148127281 : Int) * 1111387848185 * 1111387848185 := rfl
  have hBridge8 : (q11EdgeS002G035082P01LogY * q11EdgeS002G035082P01LogY) = N3.frac (141044611203148127281) (1235182949093284607794225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P01LogY ^ 2) = (q11EdgeS002G035082P01LogY * q11EdgeS002G035082P01LogY) := pow_two q11EdgeS002G035082P01LogY
  have hBridge10 : (q11EdgeS002G035082P01LogY ^ 2) = N3.frac (141044611203148127281) (1235182949093284607794225) := hBridge9.trans hBridge8
  have hInt11 : (1235182949093284607794225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1235182949093284607794225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1525676917730783714911860459390372383619943350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (141044611203148127281 : Int) * (141044611203148127281 : Int) * (1525676917730783714911860459390372383619943350625 : Int) = (19893582349447218216723426999777376452961 : Int) * 1235182949093284607794225 * 1235182949093284607794225 := rfl
  have hBridge15 : (q11EdgeS002G035082P01LogP1 * (q11EdgeS002G035082P01LogY ^ 2)) = N3.frac (19893582349447218216723426999777376452961) (1525676917730783714911860459390372383619943350625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1525676917730783714911860459390372383619943350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1525676917730783714911860459390372383619943350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19893582349447218216723426999777376452961 : Int) * 1525676917730783714911860459390372383619943350625 = (19893582349447218216723426999777376452961 : Int) * 1525676917730783714911860459390372383619943350625 := rfl
  have hBridge19 : (q11EdgeS002G035082P01LogP1 * (q11EdgeS002G035082P01LogY ^ 2)) = q11EdgeS002G035082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P01LogY ^ 2) 1 q11EdgeS002G035082P01LogP1 q11EdgeS002G035082P01LogP2 q11EdgeS002G035082P01LogP1_exact hBridge19
theorem q11EdgeS002G035082P01LogP3_exact : (q11EdgeS002G035082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G035082P01LogP3 := by
  have hBridge1 : q11EdgeS002G035082P01LogP3 = N3.frac (2805882587915592957610427962052809739333730473501373537329041) (1884490114606261989957225317938579541576783643786886652330865837025140625) := rfl
  have hBridge2 : q11EdgeS002G035082P01LogP2 = N3.frac (19893582349447218216723426999777376452961) (1525676917730783714911860459390372383619943350625) := rfl
  have hBridge3 : q11EdgeS002G035082P01LogY = N3.frac (11876220409) (1111387848185) := rfl
  have hInt4 : (1111387848185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1111387848185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1235182949093284607794225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11876220409 : Int) * (11876220409 : Int) * (1235182949093284607794225 : Int) = (141044611203148127281 : Int) * 1111387848185 * 1111387848185 := rfl
  have hBridge8 : (q11EdgeS002G035082P01LogY * q11EdgeS002G035082P01LogY) = N3.frac (141044611203148127281) (1235182949093284607794225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P01LogY ^ 2) = (q11EdgeS002G035082P01LogY * q11EdgeS002G035082P01LogY) := pow_two q11EdgeS002G035082P01LogY
  have hBridge10 : (q11EdgeS002G035082P01LogY ^ 2) = N3.frac (141044611203148127281) (1235182949093284607794225) := hBridge9.trans hBridge8
  have hInt11 : (1525676917730783714911860459390372383619943350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1235182949093284607794225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1884490114606261989957225317938579541576783643786886652330865837025140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19893582349447218216723426999777376452961 : Int) * (141044611203148127281 : Int) * (1884490114606261989957225317938579541576783643786886652330865837025140625 : Int) = (2805882587915592957610427962052809739333730473501373537329041 : Int) * 1525676917730783714911860459390372383619943350625 * 1235182949093284607794225 := rfl
  have hBridge15 : (q11EdgeS002G035082P01LogP2 * (q11EdgeS002G035082P01LogY ^ 2)) = N3.frac (2805882587915592957610427962052809739333730473501373537329041) (1884490114606261989957225317938579541576783643786886652330865837025140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1884490114606261989957225317938579541576783643786886652330865837025140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1884490114606261989957225317938579541576783643786886652330865837025140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2805882587915592957610427962052809739333730473501373537329041 : Int) * 1884490114606261989957225317938579541576783643786886652330865837025140625 = (2805882587915592957610427962052809739333730473501373537329041 : Int) * 1884490114606261989957225317938579541576783643786886652330865837025140625 := rfl
  have hBridge19 : (q11EdgeS002G035082P01LogP2 * (q11EdgeS002G035082P01LogY ^ 2)) = q11EdgeS002G035082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P01LogY ^ 2) 2 q11EdgeS002G035082P01LogP2 q11EdgeS002G035082P01LogP3 q11EdgeS002G035082P01LogP2_exact hBridge19
theorem q11EdgeS002G035082P01LogP4_exact : (q11EdgeS002G035082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G035082P01LogP4 := by
  have hBridge1 : q11EdgeS002G035082P01LogP4 = N3.frac (395754618694237902645920852088491768389323044783692148905673995937696225845667521) (2327690057296504579855113222814193418604007451881650941698285290902937089351301336734151687890625) := rfl
  have hBridge2 : q11EdgeS002G035082P01LogP3 = N3.frac (2805882587915592957610427962052809739333730473501373537329041) (1884490114606261989957225317938579541576783643786886652330865837025140625) := rfl
  have hBridge3 : q11EdgeS002G035082P01LogY = N3.frac (11876220409) (1111387848185) := rfl
  have hInt4 : (1111387848185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1111387848185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1235182949093284607794225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11876220409 : Int) * (11876220409 : Int) * (1235182949093284607794225 : Int) = (141044611203148127281 : Int) * 1111387848185 * 1111387848185 := rfl
  have hBridge8 : (q11EdgeS002G035082P01LogY * q11EdgeS002G035082P01LogY) = N3.frac (141044611203148127281) (1235182949093284607794225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P01LogY ^ 2) = (q11EdgeS002G035082P01LogY * q11EdgeS002G035082P01LogY) := pow_two q11EdgeS002G035082P01LogY
  have hBridge10 : (q11EdgeS002G035082P01LogY ^ 2) = N3.frac (141044611203148127281) (1235182949093284607794225) := hBridge9.trans hBridge8
  have hInt11 : (1884490114606261989957225317938579541576783643786886652330865837025140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1235182949093284607794225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2327690057296504579855113222814193418604007451881650941698285290902937089351301336734151687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2805882587915592957610427962052809739333730473501373537329041 : Int) * (141044611203148127281 : Int) * (2327690057296504579855113222814193418604007451881650941698285290902937089351301336734151687890625 : Int) = (395754618694237902645920852088491768389323044783692148905673995937696225845667521 : Int) * 1884490114606261989957225317938579541576783643786886652330865837025140625 * 1235182949093284607794225 := rfl
  have hBridge15 : (q11EdgeS002G035082P01LogP3 * (q11EdgeS002G035082P01LogY ^ 2)) = N3.frac (395754618694237902645920852088491768389323044783692148905673995937696225845667521) (2327690057296504579855113222814193418604007451881650941698285290902937089351301336734151687890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2327690057296504579855113222814193418604007451881650941698285290902937089351301336734151687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2327690057296504579855113222814193418604007451881650941698285290902937089351301336734151687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (395754618694237902645920852088491768389323044783692148905673995937696225845667521 : Int) * 2327690057296504579855113222814193418604007451881650941698285290902937089351301336734151687890625 = (395754618694237902645920852088491768389323044783692148905673995937696225845667521 : Int) * 2327690057296504579855113222814193418604007451881650941698285290902937089351301336734151687890625 := rfl
  have hBridge19 : (q11EdgeS002G035082P01LogP3 * (q11EdgeS002G035082P01LogY ^ 2)) = q11EdgeS002G035082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P01LogY ^ 2) 3 q11EdgeS002G035082P01LogP3 q11EdgeS002G035082P01LogP4 q11EdgeS002G035082P01LogP3_exact hBridge19
theorem q11EdgeS002G035082P01LogP5_exact : (q11EdgeS002G035082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G035082P01LogP5 := by
  have hBridge1 : q11EdgeS002G035082P01LogP5 = N3.frac (55819056325578922570690440787617874984699065844926408549298820228858210200413311368788318418515740401) (2875123069546613148398866291246330209713842154099217300820134130939021381892498678788176750787927084804070236424306640625) := rfl
  have hBridge2 : q11EdgeS002G035082P01LogP4 = N3.frac (395754618694237902645920852088491768389323044783692148905673995937696225845667521) (2327690057296504579855113222814193418604007451881650941698285290902937089351301336734151687890625) := rfl
  have hBridge3 : q11EdgeS002G035082P01LogY = N3.frac (11876220409) (1111387848185) := rfl
  have hInt4 : (1111387848185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1111387848185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1235182949093284607794225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11876220409 : Int) * (11876220409 : Int) * (1235182949093284607794225 : Int) = (141044611203148127281 : Int) * 1111387848185 * 1111387848185 := rfl
  have hBridge8 : (q11EdgeS002G035082P01LogY * q11EdgeS002G035082P01LogY) = N3.frac (141044611203148127281) (1235182949093284607794225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P01LogY ^ 2) = (q11EdgeS002G035082P01LogY * q11EdgeS002G035082P01LogY) := pow_two q11EdgeS002G035082P01LogY
  have hBridge10 : (q11EdgeS002G035082P01LogY ^ 2) = N3.frac (141044611203148127281) (1235182949093284607794225) := hBridge9.trans hBridge8
  have hInt11 : (2327690057296504579855113222814193418604007451881650941698285290902937089351301336734151687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1235182949093284607794225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2875123069546613148398866291246330209713842154099217300820134130939021381892498678788176750787927084804070236424306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (395754618694237902645920852088491768389323044783692148905673995937696225845667521 : Int) * (141044611203148127281 : Int) * (2875123069546613148398866291246330209713842154099217300820134130939021381892498678788176750787927084804070236424306640625 : Int) = (55819056325578922570690440787617874984699065844926408549298820228858210200413311368788318418515740401 : Int) * 2327690057296504579855113222814193418604007451881650941698285290902937089351301336734151687890625 * 1235182949093284607794225 := rfl
  have hBridge15 : (q11EdgeS002G035082P01LogP4 * (q11EdgeS002G035082P01LogY ^ 2)) = N3.frac (55819056325578922570690440787617874984699065844926408549298820228858210200413311368788318418515740401) (2875123069546613148398866291246330209713842154099217300820134130939021381892498678788176750787927084804070236424306640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2875123069546613148398866291246330209713842154099217300820134130939021381892498678788176750787927084804070236424306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2875123069546613148398866291246330209713842154099217300820134130939021381892498678788176750787927084804070236424306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (55819056325578922570690440787617874984699065844926408549298820228858210200413311368788318418515740401 : Int) * 2875123069546613148398866291246330209713842154099217300820134130939021381892498678788176750787927084804070236424306640625 = (55819056325578922570690440787617874984699065844926408549298820228858210200413311368788318418515740401 : Int) * 2875123069546613148398866291246330209713842154099217300820134130939021381892498678788176750787927084804070236424306640625 := rfl
  have hBridge19 : (q11EdgeS002G035082P01LogP4 * (q11EdgeS002G035082P01LogY ^ 2)) = q11EdgeS002G035082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P01LogY ^ 2) 4 q11EdgeS002G035082P01LogP4 q11EdgeS002G035082P01LogP5 q11EdgeS002G035082P01LogP4_exact hBridge19
theorem q11EdgeS002G035082P01LogP6_exact : (q11EdgeS002G035082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G035082P01LogP6 := by
  have hBridge1 : q11EdgeS002G035082P01LogP6 = N3.frac (7872977097167905242916168360709562179036500650343423373209836273989400527028752776328041809436981443066621269084301979681) (3551302992048722449504270389518414782873683031991283622833988604182870420495835899763666817903813917809592960174847044581221916867288301025390625) := rfl
  have hBridge2 : q11EdgeS002G035082P01LogP5 = N3.frac (55819056325578922570690440787617874984699065844926408549298820228858210200413311368788318418515740401) (2875123069546613148398866291246330209713842154099217300820134130939021381892498678788176750787927084804070236424306640625) := rfl
  have hBridge3 : q11EdgeS002G035082P01LogY = N3.frac (11876220409) (1111387848185) := rfl
  have hInt4 : (1111387848185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1111387848185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1235182949093284607794225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11876220409 : Int) * (11876220409 : Int) * (1235182949093284607794225 : Int) = (141044611203148127281 : Int) * 1111387848185 * 1111387848185 := rfl
  have hBridge8 : (q11EdgeS002G035082P01LogY * q11EdgeS002G035082P01LogY) = N3.frac (141044611203148127281) (1235182949093284607794225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P01LogY ^ 2) = (q11EdgeS002G035082P01LogY * q11EdgeS002G035082P01LogY) := pow_two q11EdgeS002G035082P01LogY
  have hBridge10 : (q11EdgeS002G035082P01LogY ^ 2) = N3.frac (141044611203148127281) (1235182949093284607794225) := hBridge9.trans hBridge8
  have hInt11 : (2875123069546613148398866291246330209713842154099217300820134130939021381892498678788176750787927084804070236424306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1235182949093284607794225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3551302992048722449504270389518414782873683031991283622833988604182870420495835899763666817903813917809592960174847044581221916867288301025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55819056325578922570690440787617874984699065844926408549298820228858210200413311368788318418515740401 : Int) * (141044611203148127281 : Int) * (3551302992048722449504270389518414782873683031991283622833988604182870420495835899763666817903813917809592960174847044581221916867288301025390625 : Int) = (7872977097167905242916168360709562179036500650343423373209836273989400527028752776328041809436981443066621269084301979681 : Int) * 2875123069546613148398866291246330209713842154099217300820134130939021381892498678788176750787927084804070236424306640625 * 1235182949093284607794225 := rfl
  have hBridge15 : (q11EdgeS002G035082P01LogP5 * (q11EdgeS002G035082P01LogY ^ 2)) = N3.frac (7872977097167905242916168360709562179036500650343423373209836273989400527028752776328041809436981443066621269084301979681) (3551302992048722449504270389518414782873683031991283622833988604182870420495835899763666817903813917809592960174847044581221916867288301025390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3551302992048722449504270389518414782873683031991283622833988604182870420495835899763666817903813917809592960174847044581221916867288301025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3551302992048722449504270389518414782873683031991283622833988604182870420495835899763666817903813917809592960174847044581221916867288301025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7872977097167905242916168360709562179036500650343423373209836273989400527028752776328041809436981443066621269084301979681 : Int) * 3551302992048722449504270389518414782873683031991283622833988604182870420495835899763666817903813917809592960174847044581221916867288301025390625 = (7872977097167905242916168360709562179036500650343423373209836273989400527028752776328041809436981443066621269084301979681 : Int) * 3551302992048722449504270389518414782873683031991283622833988604182870420495835899763666817903813917809592960174847044581221916867288301025390625 := rfl
  have hBridge19 : (q11EdgeS002G035082P01LogP5 * (q11EdgeS002G035082P01LogY ^ 2)) = q11EdgeS002G035082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P01LogY ^ 2) 5 q11EdgeS002G035082P01LogP5 q11EdgeS002G035082P01LogP6 q11EdgeS002G035082P01LogP5_exact hBridge19
def q11EdgeS002G035082P01LogPositive : QI := ⟨((1547746287797 : Rat) / 1099511627776), ((1547746287799 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G035082P01LogPositive_exact : logPos q11EdgeS002G035082P01LogArgument q11EdgeS002G035082P01LogK = q11EdgeS002G035082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G035082P01LogArgument q11EdgeS002G035082P01LogK q11EdgeS002G035082P01LogDown q11EdgeS002G035082P01LogUp q11EdgeS002G035082P01LogY q11EdgeS002G035082P01LogH0 q11EdgeS002G035082P01LogP6 q11EdgeS002G035082P01LogPositive
    q11EdgeS002G035082P01LogDown_exact q11EdgeS002G035082P01LogUp_exact q11EdgeS002G035082P01LogY_exact q11EdgeS002G035082P01LogH0_exact q11EdgeS002G035082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082P01LogDown = N3.frac (561632034297) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G035082P01LogUp = N3.frac (1123264068595) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G035082P01LogY = N3.frac (11876220409) (1111387848185) := rfl
  have hBridge7 : q11EdgeS002G035082P01LogH0 = N3.frac (1992536131572377773285061113334711003073679650133221976887575927567666109318730180844282166145758345897991418646366235334588) (1992460287195802911840414339833706835331692612790757589468352952740741817651501584400206488296033469769220673842044501953125) := rfl
  have hBridge8 : q11EdgeS002G035082P01LogP6 = N3.frac (7872977097167905242916168360709562179036500650343423373209836273989400527028752776328041809436981443066621269084301979681) (3551302992048722449504270389518414782873683031991283622833988604182870420495835899763666817903813917809592960174847044581221916867288301025390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (561632034297 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 561632034296 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G035082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1111387848185 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1111387848184 rfl
  have hInt15 : (0 : Int) * 1111387848185 ≤ (11876220409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11876220409 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G035082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1111387848185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1992460287195802911840414339833706835331692612790757589468352952740741817651501584400206488296033469769220673842044501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2214396151180610505953675351266600770451415983663380485015190406302624046900347996120663652897004025237553413245725555606693623486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11876220409 : Int) * (1992536131572377773285061113334711003073679650133221976887575927567666109318730180844282166145758345897991418646366235334588 : Int) * (2214396151180610505953675351266600770451415983663380485015190406302624046900347996120663652897004025237553413245725555606693623486328125 : Int) = (23663798271449782171746017768997956862820495991640150410839555529516221975988728459707124712534984136335807118234837837769130949206492 : Int) * 1111387848185 * 1992460287195802911840414339833706835331692612790757589468352952740741817651501584400206488296033469769220673842044501953125 := rfl
  have hBridge21 : (q11EdgeS002G035082P01LogY * q11EdgeS002G035082P01LogH0) = N3.frac (23663798271449782171746017768997956862820495991640150410839555529516221975988728459707124712534984136335807118234837837769130949206492) (2214396151180610505953675351266600770451415983663380485015190406302624046900347996120663652897004025237553413245725555606693623486328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2214396151180610505953675351266600770451415983663380485015190406302624046900347996120663652897004025237553413245725555606693623486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2214396151180610505953675351266600770451415983663380485015190406302624046900347996120663652897004025237553413245725555606693623486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (23663798271449782171746017768997956862820495991640150410839555529516221975988728459707124712534984136335807118234837837769130949206492 : Int) * (2214396151180610505953675351266600770451415983663380485015190406302624046900347996120663652897004025237553413245725555606693623486328125 : Int) = (47327596542899564343492035537995913725640991983280300821679111059032443951977456919414249425069968272671614236469675675538261898412984 : Int) * 1 * 2214396151180610505953675351266600770451415983663380485015190406302624046900347996120663652897004025237553413245725555606693623486328125 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G035082P01LogY * q11EdgeS002G035082P01LogH0)) = N3.frac (47327596542899564343492035537995913725640991983280300821679111059032443951977456919414249425069968272671614236469675675538261898412984) (2214396151180610505953675351266600770451415983663380485015190406302624046900347996120663652897004025237553413245725555606693623486328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1111387848185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3551302992048722449504270389518414782873683031991283622833988604182870420495835899763666817903813917809592960174847044581221916867288301025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3946874990585981807832853388175282783970276575590539221257497726283612046871553181391215014795405982419057968559447658238630990645096501092633415767822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11876220409 : Int) * (7872977097167905242916168360709562179036500650343423373209836273989400527028752776328041809436981443066621269084301979681 : Int) * (3946874990585981807832853388175282783970276575590539221257497726283612046871553181391215014795405982419057968559447658238630990645096501092633415767822265625 : Int) = (93501211280975052345699101361538976072127800979550337523842281396701434388774229852042502216240767813502079062572467912606595509529 : Int) * 1111387848185 * 3551302992048722449504270389518414782873683031991283622833988604182870420495835899763666817903813917809592960174847044581221916867288301025390625 := rfl
  have hBridge31 : (q11EdgeS002G035082P01LogY * q11EdgeS002G035082P01LogP6) = N3.frac (93501211280975052345699101361538976072127800979550337523842281396701434388774229852042502216240767813502079062572467912606595509529) (3946874990585981807832853388175282783970276575590539221257497726283612046871553181391215014795405982419057968559447658238630990645096501092633415767822265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1111387848185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1111387848185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1235182949093284607794225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (11876220409 : Int) * (11876220409 : Int) * (1235182949093284607794225 : Int) = (141044611203148127281 : Int) * 1111387848185 * 1111387848185 := rfl
  have hBridge36 : (q11EdgeS002G035082P01LogY * q11EdgeS002G035082P01LogY) = N3.frac (141044611203148127281) (1235182949093284607794225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G035082P01LogY ^ 2) = (q11EdgeS002G035082P01LogY * q11EdgeS002G035082P01LogY) := pow_two q11EdgeS002G035082P01LogY
  have hBridge38 : (q11EdgeS002G035082P01LogY ^ 2) = N3.frac (141044611203148127281) (1235182949093284607794225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1235182949093284607794225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1235182949093284607794225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1235182949093284607794225 - (141044611203148127281 : Int) * 1) * (1235182949093284607794225 : Int) = (1235041904482081459666944 : Int) * 1 * 1235182949093284607794225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G035082P01LogY ^ 2)) = N3.frac (1235041904482081459666944) (1235182949093284607794225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (3946874990585981807832853388175282783970276575590539221257497726283612046871553181391215014795405982419057968559447658238630990645096501092633415767822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1235182949093284607794225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3946424299901720600284909168109738124357708783296607243229316073909331407663974074734127754012976240961918032221979413728590033043912673309648486400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1235041904482081459666944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (93501211280975052345699101361538976072127800979550337523842281396701434388774229852042502216240767813502079062572467912606595509529 : Int) * 1235182949093284607794225 * (3946424299901720600284909168109738124357708783296607243229316073909331407663974074734127754012976240961918032221979413728590033043912673309648486400000000000 : Int) = (93501211280975052345699101361538976072127800979550337523842281396701434388774229852042502216240767813502079062572467912606595509529 : Int) * 3946874990585981807832853388175282783970276575590539221257497726283612046871553181391215014795405982419057968559447658238630990645096501092633415767822265625 * (1235041904482081459666944 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G035082P01LogY * q11EdgeS002G035082P01LogP6) / ((1 : Rat) - (q11EdgeS002G035082P01LogY ^ 2))) = N3.frac (93501211280975052345699101361538976072127800979550337523842281396701434388774229852042502216240767813502079062572467912606595509529) (3946424299901720600284909168109738124357708783296607243229316073909331407663974074734127754012976240961918032221979413728590033043912673309648486400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3946424299901720600284909168109738124357708783296607243229316073909331407663974074734127754012976240961918032221979413728590033043912673309648486400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1973212149950860300142454584054869062178854391648303621614658036954665703831987037367063877006488120480959016110989706864295016521956336654824243200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (93501211280975052345699101361538976072127800979550337523842281396701434388774229852042502216240767813502079062572467912606595509529 : Int) * (1973212149950860300142454584054869062178854391648303621614658036954665703831987037367063877006488120480959016110989706864295016521956336654824243200000000000 : Int) = (93501211280975052345699101361538976072127800979550337523842281396701434388774229852042502216240767813502079062572467912606595509529 : Int) * 1 * 3946424299901720600284909168109738124357708783296607243229316073909331407663974074734127754012976240961918032221979413728590033043912673309648486400000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G035082P01LogY * q11EdgeS002G035082P01LogP6) / ((1 : Rat) - (q11EdgeS002G035082P01LogY ^ 2)))) = N3.frac (93501211280975052345699101361538976072127800979550337523842281396701434388774229852042502216240767813502079062572467912606595509529) (1973212149950860300142454584054869062178854391648303621614658036954665703831987037367063877006488120480959016110989706864295016521956336654824243200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G035082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G035082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G035082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G035082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1123264068595 : Int) * 549755813888 - (561632034297 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS002G035082P01LogUp - q11EdgeS002G035082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1123264068594 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (561632034297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1123264068594 : Int) = (1 : Int) * 1099511627776 * (561632034297 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G035082P01LogUp - q11EdgeS002G035082P01LogDown) / q11EdgeS002G035082P01LogDown) = N3.frac (1) (1123264068594) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2214396151180610505953675351266600770451415983663380485015190406302624046900347996120663652897004025237553413245725555606693623486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (1973212149950860300142454584054869062178854391648303621614658036954665703831987037367063877006488120480959016110989706864295016521956336654824243200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (455812006638648729332907008916674753363315364470758136592986006536527777585189005631791755588498755831101532721638622285652148816571913767264400179200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((47327596542899564343492035537995913725640991983280300821679111059032443951977456919414249425069968272671614236469675675538261898412984 : Int) * 1973212149950860300142454584054869062178854391648303621614658036954665703831987037367063877006488120480959016110989706864295016521956336654824243200000000000 - (93501211280975052345699101361538976072127800979550337523842281396701434388774229852042502216240767813502079062572467912606595509529 : Int) * 2214396151180610505953675351266600770451415983663380485015190406302624046900347996120663652897004025237553413245725555606693623486328125) * (455812006638648729332907008916674753363315364470758136592986006536527777585189005631791755588498755831101532721638622285652148816571913767264400179200000000000 : Int) = (9741927494817042075247669767480987814842617565878838934803245768935598326638510611381614335401629320584470888830341552254373505038895482049706797016238165617 : Int) * 2214396151180610505953675351266600770451415983663380485015190406302624046900347996120663652897004025237553413245725555606693623486328125 * 1973212149950860300142454584054869062178854391648303621614658036954665703831987037367063877006488120480959016110989706864295016521956336654824243200000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G035082P01LogY * q11EdgeS002G035082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G035082P01LogY * q11EdgeS002G035082P01LogP6) / ((1 : Rat) - (q11EdgeS002G035082P01LogY ^ 2))))) = N3.frac (9741927494817042075247669767480987814842617565878838934803245768935598326638510611381614335401629320584470888830341552254373505038895482049706797016238165617) (455812006638648729332907008916674753363315364470758136592986006536527777585189005631791755588498755831101532721638622285652148816571913767264400179200000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G035082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (455812006638648729332907008916674753363315364470758136592986006536527777585189005631791755588498755831101532721638622285652148816571913767264400179200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (4451289127330553997391670008951901888313626606159747427665878970083279077980361383122966363168933162413100905484752170758321765786835095383441408000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((9741927494817042075247669767480987814842617565878838934803245768935598326638510611381614335401629320584470888830341552254373505038895482049706797016238165617 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 455812006638648729332907008916674753363315364470758136592986006536527777585189005631791755588498755831101532721638622285652148816571913767264400179200000000000) * (4451289127330553997391670008951901888313626606159747427665878970083279077980361383122966363168933162413100905484752170758321765786835095383441408000000000000000000000 : Int) = (6265933027624198474190887308079237368873716637876785107117450670661201070511864360529792885469495270571101443446531006333457356497337720014328893139742195757803793897 : Int) * 455812006638648729332907008916674753363315364470758136592986006536527777585189005631791755588498755831101532721638622285652148816571913767264400179200000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G035082P01LogY * q11EdgeS002G035082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G035082P01LogY * q11EdgeS002G035082P01LogP6) / ((1 : Rat) - (q11EdgeS002G035082P01LogY ^ 2))))) + ((q11EdgeS002G035082P01LogK : Rat) * L2.lo)) = N3.frac (6265933027624198474190887308079237368873716637876785107117450670661201070511864360529792885469495270571101443446531006333457356497337720014328893139742195757803793897) (4451289127330553997391670008951901888313626606159747427665878970083279077980361383122966363168933162413100905484752170758321765786835095383441408000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2214396151180610505953675351266600770451415983663380485015190406302624046900347996120663652897004025237553413245725555606693623486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1973212149950860300142454584054869062178854391648303621614658036954665703831987037367063877006488120480959016110989706864295016521956336654824243200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (91162401327729745866581401783334950672663072894151627318597201307305555517037801126358351117699751166220306544327724457130429763314382753452880035840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((47327596542899564343492035537995913725640991983280300821679111059032443951977456919414249425069968272671614236469675675538261898412984 : Int) * 1973212149950860300142454584054869062178854391648303621614658036954665703831987037367063877006488120480959016110989706864295016521956336654824243200000000000 + (93501211280975052345699101361538976072127800979550337523842281396701434388774229852042502216240767813502079062572467912606595509529 : Int) * 2214396151180610505953675351266600770451415983663380485015190406302624046900347996120663652897004025237553413245725555606693623486328125) * (91162401327729745866581401783334950672663072894151627318597201307305555517037801126358351117699751166220306544327724457130429763314382753452880035840000000000 : Int) = (1948385498963408415049542593008119925063360255772733593162038218395930175778889325303123922292863386855732506493273091097820668599884478105976484252672713603 : Int) * 2214396151180610505953675351266600770451415983663380485015190406302624046900347996120663652897004025237553413245725555606693623486328125 * 1973212149950860300142454584054869062178854391648303621614658036954665703831987037367063877006488120480959016110989706864295016521956336654824243200000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G035082P01LogY * q11EdgeS002G035082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G035082P01LogY * q11EdgeS002G035082P01LogP6) / ((1 : Rat) - (q11EdgeS002G035082P01LogY ^ 2))))) = N3.frac (1948385498963408415049542593008119925063360255772733593162038218395930175778889325303123922292863386855732506493273091097820668599884478105976484252672713603) (91162401327729745866581401783334950672663072894151627318597201307305555517037801126358351117699751166220306544327724457130429763314382753452880035840000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (91162401327729745866581401783334950672663072894151627318597201307305555517037801126358351117699751166220306544327724457130429763314382753452880035840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1123264068594 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (91162401327729745866581401783334950672663072894151627318597201307305555517037801126358351117699751166220306544327724457130429763314382753452880035840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1948385498963408415049542593008119925063360255772733593162038218395930175778889325303123922292863386855732506493273091097820668599884478105976484252672713603 : Int) * 1123264068594 + (1 : Int) * 91162401327729745866581401783334950672663072894151627318597201307305555517037801126358351117699751166220306544327724457130429763314382753452880035840000000000) * (91162401327729745866581401783334950672663072894151627318597201307305555517037801126358351117699751166220306544327724457130429763314382753452880035840000000000 : Int) = (1948385499044566892273726007727139009220726548988112663512765808419992988436235224485375995375379741065938611622025309047205752103860401746002227612672713603 : Int) * 91162401327729745866581401783334950672663072894151627318597201307305555517037801126358351117699751166220306544327724457130429763314382753452880035840000000000 * 1123264068594 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G035082P01LogY * q11EdgeS002G035082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G035082P01LogY * q11EdgeS002G035082P01LogP6) / ((1 : Rat) - (q11EdgeS002G035082P01LogY ^ 2))))) + ((q11EdgeS002G035082P01LogUp - q11EdgeS002G035082P01LogDown) / q11EdgeS002G035082P01LogDown)) = N3.frac (1948385499044566892273726007727139009220726548988112663512765808419992988436235224485375995375379741065938611622025309047205752103860401746002227612672713603) (91162401327729745866581401783334950672663072894151627318597201307305555517037801126358351117699751166220306544327724457130429763314382753452880035840000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G035082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (91162401327729745866581401783334950672663072894151627318597201307305555517037801126358351117699751166220306544327724457130429763314382753452880035840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (4451289127330553997391670008951901888313626606159747427665878970083279077980361383122966363168933162413100905484752170758321765786835095383441408000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1948385499044566892273726007727139009220726548988112663512765808419992988436235224485375995375379741065938611622025309047205752103860401746002227612672713603 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 91162401327729745866581401783334950672663072894151627318597201307305555517037801126358351117699751166220306544327724457130429763314382753452880035840000000000) * (4451289127330553997391670008951901888313626606159747427665878970083279077980361383122966363168933162413100905484752170758321765786835095383441408000000000000000000000 : Int) = (6265933027628161290470502388981893664673783329252713563069474244900516333097104961351260865905487920922749936419741772980370035412608069342957883751854199956363645463 : Int) * 91162401327729745866581401783334950672663072894151627318597201307305555517037801126358351117699751166220306544327724457130429763314382753452880035840000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G035082P01LogY * q11EdgeS002G035082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G035082P01LogY * q11EdgeS002G035082P01LogP6) / ((1 : Rat) - (q11EdgeS002G035082P01LogY ^ 2))))) + ((q11EdgeS002G035082P01LogUp - q11EdgeS002G035082P01LogDown) / q11EdgeS002G035082P01LogDown)) + ((q11EdgeS002G035082P01LogK : Rat) * L2.hi)) = N3.frac (6265933027628161290470502388981893664673783329252713563069474244900516333097104961351260865905487920922749936419741772980370035412608069342957883751854199956363645463) (4451289127330553997391670008951901888313626606159747427665878970083279077980361383122966363168933162413100905484752170758321765786835095383441408000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (4451289127330553997391670008951901888313626606159747427665878970083279077980361383122966363168933162413100905484752170758321765786835095383441408000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1547746287797 : Int) * 4451289127330553997391670008951901888313626606159747427665878970083279077980361383122966363168933162413100905484752170758321765786835095383441408000000000000000000000 ≤ (6265933027624198474190887308079237368873716637876785107117450670661201070511864360529792885469495270571101443446531006333457356497337720014328893139742195757803793897 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1469832766501551646257169078657460120757114511478757726595262360472521769530225877094635617080680165513985316425096050029626650239443805651402918655291282518884483072 rfl
  have hInt114 : (6265933027624198474190887308079237368873716637876785107117450670661201070511864360529792885469495270571101443446531006333457356497337720014328893139742195757803793897 : Int) * 1099511627776 < ((1547746287797 : Int)+1) * 4451289127330553997391670008951901888313626606159747427665878970083279077980361383122966363168933162413100905484752170758321765786835095383441408000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2981456360829002351134500930294441767556512094680989701070616609610757308450135506028330746088252996899115589059656120728695115547391289732038489344708717481115516927 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G035082P01LogY * q11EdgeS002G035082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G035082P01LogY * q11EdgeS002G035082P01LogP6) / ((1 : Rat) - (q11EdgeS002G035082P01LogY ^ 2))))) + ((q11EdgeS002G035082P01LogK : Rat) * L2.lo))) = N3.frac (1547746287797) 1099511627776 := root129_rdn_cert (1547746287797 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (4451289127330553997391670008951901888313626606159747427665878970083279077980361383122966363168933162413100905484752170758321765786835095383441408000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1547746287799 : Int)-1) * 4451289127330553997391670008951901888313626606159747427665878970083279077980361383122966363168933162413100905484752170758321765786835095383441408000000000000000000000 < (6265933027628161290470502388981893664673783329252713563069474244900516333097104961351260865905487920922749936419741772980370035412608069342957883751854199956363645463 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1375706217347807618863054267091438316549205652446766171924488731128005653366366429013270420425200317053152408016192918333040657881618936575053868243579992812487180287 rfl
  have hInt118 : (6265933027628161290470502388981893664673783329252713563069474244900516333097104961351260865905487920922749936419741772980370035412608069342957883751854199956363645463 : Int) * 1099511627776 ≤ (1547746287799 : Int) * 4451289127330553997391670008951901888313626606159747427665878970083279077980361383122966363168933162413100905484752170758321765786835095383441408000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3075582909982746378528615741860463571764420953712981255741390238955273424613994954109695942743732845359948497468559252425281107905216158808387539756420007187512819712 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G035082P01LogY * q11EdgeS002G035082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G035082P01LogY * q11EdgeS002G035082P01LogP6) / ((1 : Rat) - (q11EdgeS002G035082P01LogY ^ 2))))) + ((q11EdgeS002G035082P01LogUp - q11EdgeS002G035082P01LogDown) / q11EdgeS002G035082P01LogDown)) + ((q11EdgeS002G035082P01LogK : Rat) * L2.hi))) = N3.frac (1547746287799) 1099511627776 := root129_rup_cert (1547746287799 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G035082P01LogPositive.lo = N3.frac (1547746287797) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G035082P01LogPositive.hi = N3.frac (1547746287799) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1547746287797 : Int) * 1099511627776 = (1547746287797 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G035082P01LogY * q11EdgeS002G035082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G035082P01LogY * q11EdgeS002G035082P01LogP6) / ((1 : Rat) - (q11EdgeS002G035082P01LogY ^ 2))))) + ((q11EdgeS002G035082P01LogK : Rat) * L2.lo))) = q11EdgeS002G035082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1547746287799 : Int) * 1099511627776 = (1547746287799 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G035082P01LogY * q11EdgeS002G035082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G035082P01LogY * q11EdgeS002G035082P01LogP6) / ((1 : Rat) - (q11EdgeS002G035082P01LogY ^ 2))))) + ((q11EdgeS002G035082P01LogUp - q11EdgeS002G035082P01LogDown) / q11EdgeS002G035082P01LogDown)) + ((q11EdgeS002G035082P01LogK : Rat) * L2.hi))) = q11EdgeS002G035082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G035082P01LogValue : QI := ⟨((1547746287797 : Rat) / 1099511627776), ((1547746287799 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G035082P01LogValue_exact : logI q11EdgeS002G035082P01LogArgument = q11EdgeS002G035082P01LogValue := by
  refine q11LogI082_exact q11EdgeS002G035082P01LogArgument q11EdgeS002G035082P01LogK q11EdgeS002G035082P01LogPositive q11EdgeS002G035082P01LogValue q11EdgeS002G035082P01LogK_exact q11EdgeS002G035082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082P01LogArgument = N3.frac (25944626990314824120164918081856941148874369) (6349001061220553432808116335970010006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6349001061220553432808116335970010006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6349001061220553432808116335970010006249999 rfl
  have hInt7 : (0 : Int) * 6349001061220553432808116335970010006250000 < (25944626990314824120164918081856941148874369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25944626990314824120164918081856941148874368 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G035082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G035082P01LogPositive.lo = N3.frac (1547746287797) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G035082P01LogPositive.hi = N3.frac (1547746287799) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G035082P01LogValue.lo = N3.frac (1547746287797) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G035082P01LogValue.hi = N3.frac (1547746287799) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1547746287797 : Int) * 1099511627776 = (1547746287797 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G035082P01LogPositive.lo = q11EdgeS002G035082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1547746287799 : Int) * 1099511627776 = (1547746287799 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G035082P01LogPositive.hi = q11EdgeS002G035082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G035082P01AtanMagnitude : Rat := ((724020255190325987209 : Rat) / 72641954475000000000)
def q11EdgeS002G035082P01AtanReduced : Rat := ((72641954475000000000 : Rat) / 724020255190325987209)
def q11EdgeS002G035082P01AtanRatio : Rat := ((72641954475000000000 : Rat) / 724020255190325987209)
def q11EdgeS002G035082P01AtanDown : Rat := ((27578880921 : Rat) / 274877906944)
def q11EdgeS002G035082P01AtanUp : Rat := ((110315523685 : Rat) / 1099511627776)
def q11EdgeS002G035082P01AtanIndex : Nat := 0
theorem q11EdgeS002G035082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G035082P01AtanArgument = q11EdgeS002G035082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G035082P01AtanArgument = N3.frac (724020255190325987209) (72641954475000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (72641954475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72641954474999999999 rfl
  have hInt5 : (0 : Int) * 72641954475000000000 ≤ (724020255190325987209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 724020255190325987209 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G035082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G035082P01AtanMagnitude = N3.frac (724020255190325987209) (72641954475000000000) := rfl
  have hInt8 : (72641954475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (72641954475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (724020255190325987209 : Int) * 72641954475000000000 = (724020255190325987209 : Int) * 72641954475000000000 := rfl
  have hBridge11 : q11EdgeS002G035082P01AtanArgument = q11EdgeS002G035082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G035082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G035082P01AtanMagnitude = q11EdgeS002G035082P01AtanReduced := by
  have hBridge1 : q11EdgeS002G035082P01AtanMagnitude = N3.frac (724020255190325987209) (72641954475000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (72641954475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72641954474999999999 rfl
  have hInt5 : (1 : Int) * 72641954475000000000 < (724020255190325987209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 651378300715325987208 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G035082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (72641954475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (724020255190325987209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (724020255190325987209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 72641954475000000000 * (724020255190325987209 : Int) = (72641954475000000000 : Int) * 1 * (724020255190325987209 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G035082P01AtanMagnitude) = N3.frac (72641954475000000000) (724020255190325987209) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G035082P01AtanReduced = N3.frac (72641954475000000000) (724020255190325987209) := rfl
  have hInt14 : (724020255190325987209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (724020255190325987209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (72641954475000000000 : Int) * 724020255190325987209 = (72641954475000000000 : Int) * 724020255190325987209 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G035082P01AtanMagnitude) = q11EdgeS002G035082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G035082P01AtanIndex_exact : atIdx q11EdgeS002G035082P01AtanReduced = q11EdgeS002G035082P01AtanIndex := by
  have hBridge1 : q11EdgeS002G035082P01AtanReduced = N3.frac (72641954475000000000) (724020255190325987209) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (724020255190325987209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 724020255190325987208 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (72641954475000000000 : Int) * 8 < (1 : Int) * 724020255190325987209 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 142884619390325987208 rfl
  have hBridge13 : q11EdgeS002G035082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G035082P01AtanIndex]
theorem q11EdgeS002G035082P01AtanRatio_exact : (q11EdgeS002G035082P01AtanReduced - (q11EdgeS002G035082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G035082P01AtanReduced * ((q11EdgeS002G035082P01AtanIndex : Rat) / 4)) = q11EdgeS002G035082P01AtanRatio := by
  have hBridge1 : q11EdgeS002G035082P01AtanReduced = N3.frac (72641954475000000000) (724020255190325987209) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G035082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G035082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G035082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G035082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (724020255190325987209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (724020255190325987209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((72641954475000000000 : Int) * 1 - (0 : Int) * 724020255190325987209) * (724020255190325987209 : Int) = (72641954475000000000 : Int) * 724020255190325987209 * 1 := rfl
  have hBridge16 : (q11EdgeS002G035082P01AtanReduced - ((q11EdgeS002G035082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (72641954475000000000) (724020255190325987209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (724020255190325987209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72641954475000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 724020255190325987209 * 1 := rfl
  have hBridge22 : (q11EdgeS002G035082P01AtanReduced * ((q11EdgeS002G035082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G035082P01AtanReduced * ((q11EdgeS002G035082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (724020255190325987209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (724020255190325987209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (72641954475000000000 : Int) * 1 * (724020255190325987209 : Int) = (72641954475000000000 : Int) * 724020255190325987209 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G035082P01AtanReduced - ((q11EdgeS002G035082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G035082P01AtanReduced * ((q11EdgeS002G035082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (72641954475000000000) (724020255190325987209) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G035082P01AtanRatio = N3.frac (72641954475000000000) (724020255190325987209) := rfl
  have hInt35 : (724020255190325987209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (724020255190325987209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (72641954475000000000 : Int) * 724020255190325987209 = (72641954475000000000 : Int) * 724020255190325987209 := rfl
  have hBridge38 : ((q11EdgeS002G035082P01AtanReduced - ((q11EdgeS002G035082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G035082P01AtanReduced * ((q11EdgeS002G035082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G035082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G035082P01AtanDown_exact : rdn q11EdgeS002G035082P01AtanRatio = q11EdgeS002G035082P01AtanDown := by
  have hBridge1 : q11EdgeS002G035082P01AtanRatio = N3.frac (72641954475000000000) (724020255190325987209) := rfl
  have hInt2 : 0 < (724020255190325987209 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (110315523684 : Int) * 724020255190325987209 ≤ (72641954475000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 493207127964879442044 rfl
  have hInt4 : (72641954475000000000 : Int) * 1099511627776 < ((110315523684 : Int)+1) * 724020255190325987209 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 230813127225446545164 rfl
  have hBridge5 : (rdn q11EdgeS002G035082P01AtanRatio) = N3.frac (110315523684) 1099511627776 := root129_rdn_cert (110315523684 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G035082P01AtanDown = N3.frac (27578880921) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (110315523684 : Int) * 274877906944 = (27578880921 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G035082P01AtanRatio) = q11EdgeS002G035082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G035082P01AtanUp_exact : rup q11EdgeS002G035082P01AtanRatio = q11EdgeS002G035082P01AtanUp := by
  have hBridge1 : q11EdgeS002G035082P01AtanRatio = N3.frac (72641954475000000000) (724020255190325987209) := rfl
  have hInt2 : 0 < (724020255190325987209 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((110315523685 : Int)-1) * 724020255190325987209 < (72641954475000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 493207127964879442043 rfl
  have hInt4 : (72641954475000000000 : Int) * 1099511627776 ≤ (110315523685 : Int) * 724020255190325987209 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 230813127225446545165 rfl
  have hBridge5 : (rup q11EdgeS002G035082P01AtanRatio) = N3.frac (110315523685) 1099511627776 := root129_rup_cert (110315523685 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G035082P01AtanUp = N3.frac (110315523685) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (110315523685 : Int) * 1099511627776 = (110315523685 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G035082P01AtanRatio) = q11EdgeS002G035082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G035082P01AtanH0 : Rat := ((944948501943904160935436769342430898527522865493445378717704192726880715038495540569647884164253787121276225087157837 : Rat) / (385 * 2 ^ 380))
def q11EdgeS002G035082P01AtanH1 : Rat := ((12472893656890394913410078688755128088915578041339389859662976620577390229111082721051037741609 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS002G035082P01AtanH2 : Rat := ((32977686195467463414455868105419986939507487431186282522069010101702637 : Rat) / (385 * 2 ^ 228))
def q11EdgeS002G035082P01AtanH3 : Rat := ((62311269568251270876744207301157036825000307495 : Rat) / (77 * 2 ^ 152))
def q11EdgeS002G035082P01AtanH4 : Rat := ((824291148929365277336327 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G035082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G035082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G035082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G035082P01AtanP1 : Rat := ((760594672854697808241 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G035082P01AtanP2 : Rat := ((578504256374944782966872927315969207514081 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G035082P01AtanP3 : Rat := ((440007255622551356200554758926753160037790954117362738845341521 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G035082P01AtanP4 : Rat := ((334667174643927841563248181201009129466905173694183199072540320467250381071813274561 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G035082P01AtanP5 : Rat := ((254546070213504314103839813418644228545118397453825559308291298710589186204649479731820577182895861457201 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G035082P01AtanP6 : Rat := ((193606385000489252064236849012244818306036968215815068910937387764777134034784302738464463475723361538081903613891283126593441 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G035082P01AtanH6_exact : hsum (-q11EdgeS002G035082P01AtanDown ^ 2) 6 0 = q11EdgeS002G035082P01AtanH6 := by
  have hBridge1 : q11EdgeS002G035082P01AtanDown = N3.frac (27578880921) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27578880921 : Int) * (27578880921 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (760594672854697808241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G035082P01AtanDown * q11EdgeS002G035082P01AtanDown) = N3.frac (760594672854697808241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P01AtanDown ^ 2) = (q11EdgeS002G035082P01AtanDown * q11EdgeS002G035082P01AtanDown) := pow_two q11EdgeS002G035082P01AtanDown
  have hBridge8 : (q11EdgeS002G035082P01AtanDown ^ 2) = N3.frac (760594672854697808241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P01AtanDown ^ 2)) = N3.frac (-760594672854697808241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (760594672854697808241) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G035082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G035082P01AtanH5_exact : hsum (-q11EdgeS002G035082P01AtanDown ^ 2) 5 1 = q11EdgeS002G035082P01AtanH5 := by
  have hBridge1 : q11EdgeS002G035082P01AtanDown = N3.frac (27578880921) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27578880921 : Int) * (27578880921 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (760594672854697808241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G035082P01AtanDown * q11EdgeS002G035082P01AtanDown) = N3.frac (760594672854697808241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P01AtanDown ^ 2) = (q11EdgeS002G035082P01AtanDown * q11EdgeS002G035082P01AtanDown) := pow_two q11EdgeS002G035082P01AtanDown
  have hBridge8 : (q11EdgeS002G035082P01AtanDown ^ 2) = N3.frac (760594672854697808241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P01AtanDown ^ 2)) = N3.frac (-760594672854697808241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (760594672854697808241) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-760594672854697808241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G035082P01AtanDown ^ 2)) * q11EdgeS002G035082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G035082P01AtanDown ^ 2)) * q11EdgeS002G035082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G035082P01AtanDown ^ 2)) * q11EdgeS002G035082P01AtanH6)) = q11EdgeS002G035082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082P01AtanDown ^ 2) 5 0 q11EdgeS002G035082P01AtanH6 q11EdgeS002G035082P01AtanH5 q11EdgeS002G035082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ad35a44134c6ef99 : q11EdgeS002G035082P01AtanH4 = N3.frac (824291148929365277336327) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G035082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P01AtanH4_exact : hsum (-q11EdgeS002G035082P01AtanDown ^ 2) 4 2 = q11EdgeS002G035082P01AtanH4 := by
  have hBridge1 : q11EdgeS002G035082P01AtanDown = N3.frac (27578880921) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27578880921 : Int) * (27578880921 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (760594672854697808241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G035082P01AtanDown * q11EdgeS002G035082P01AtanDown) = N3.frac (760594672854697808241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P01AtanDown ^ 2) = (q11EdgeS002G035082P01AtanDown * q11EdgeS002G035082P01AtanDown) := pow_two q11EdgeS002G035082P01AtanDown
  have hBridge8 : (q11EdgeS002G035082P01AtanDown ^ 2) = N3.frac (760594672854697808241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P01AtanDown ^ 2)) = N3.frac (-760594672854697808241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (760594672854697808241) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P01AtanH4 = N3.frac (824291148929365277336327) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ad35a44134c6ef99
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-760594672854697808241 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-760594672854697808241 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G035082P01AtanDown ^ 2)) * q11EdgeS002G035082P01AtanH5) = N3.frac (-760594672854697808241) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-760594672854697808241 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (824291148929365277336327 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G035082P01AtanDown ^ 2)) * q11EdgeS002G035082P01AtanH5)) = N3.frac (824291148929365277336327) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (824291148929365277336327 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (824291148929365277336327 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G035082P01AtanDown ^ 2)) * q11EdgeS002G035082P01AtanH5)) = q11EdgeS002G035082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082P01AtanDown ^ 2) 4 1 q11EdgeS002G035082P01AtanH5 q11EdgeS002G035082P01AtanH4 q11EdgeS002G035082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d555c69d8bf5969c : q11EdgeS002G035082P01AtanH3 = N3.frac (62311269568251270876744207301157036825000307495) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G035082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P01AtanH3_exact : hsum (-q11EdgeS002G035082P01AtanDown ^ 2) 3 3 = q11EdgeS002G035082P01AtanH3 := by
  have hBridge1 : q11EdgeS002G035082P01AtanDown = N3.frac (27578880921) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27578880921 : Int) * (27578880921 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (760594672854697808241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G035082P01AtanDown * q11EdgeS002G035082P01AtanDown) = N3.frac (760594672854697808241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P01AtanDown ^ 2) = (q11EdgeS002G035082P01AtanDown * q11EdgeS002G035082P01AtanDown) := pow_two q11EdgeS002G035082P01AtanDown
  have hBridge8 : (q11EdgeS002G035082P01AtanDown ^ 2) = N3.frac (760594672854697808241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P01AtanDown ^ 2)) = N3.frac (-760594672854697808241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (760594672854697808241) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P01AtanH3 = N3.frac (62311269568251270876744207301157036825000307495) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d555c69d8bf5969c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082P01AtanH4 = N3.frac (824291148929365277336327) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ad35a44134c6ef99
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-760594672854697808241 : Int) * (824291148929365277336327 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-69661272972994841402910764945821310834363423 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082P01AtanDown ^ 2)) * q11EdgeS002G035082P01AtanH4) = N3.frac (-69661272972994841402910764945821310834363423) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-69661272972994841402910764945821310834363423 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62311269568251270876744207301157036825000307495 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G035082P01AtanDown ^ 2)) * q11EdgeS002G035082P01AtanH4)) = N3.frac (62311269568251270876744207301157036825000307495) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62311269568251270876744207301157036825000307495 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62311269568251270876744207301157036825000307495 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G035082P01AtanDown ^ 2)) * q11EdgeS002G035082P01AtanH4)) = q11EdgeS002G035082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082P01AtanDown ^ 2) 3 2 q11EdgeS002G035082P01AtanH4 q11EdgeS002G035082P01AtanH3 q11EdgeS002G035082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0c02577b716f2f44 : q11EdgeS002G035082P01AtanH2 = N3.frac (32977686195467463414455868105419986939507487431186282522069010101702637) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G035082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P01AtanH2_exact : hsum (-q11EdgeS002G035082P01AtanDown ^ 2) 2 4 = q11EdgeS002G035082P01AtanH2 := by
  have hBridge1 : q11EdgeS002G035082P01AtanDown = N3.frac (27578880921) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27578880921 : Int) * (27578880921 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (760594672854697808241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G035082P01AtanDown * q11EdgeS002G035082P01AtanDown) = N3.frac (760594672854697808241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P01AtanDown ^ 2) = (q11EdgeS002G035082P01AtanDown * q11EdgeS002G035082P01AtanDown) := pow_two q11EdgeS002G035082P01AtanDown
  have hBridge8 : (q11EdgeS002G035082P01AtanDown ^ 2) = N3.frac (760594672854697808241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P01AtanDown ^ 2)) = N3.frac (-760594672854697808241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (760594672854697808241) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P01AtanH2 = N3.frac (32977686195467463414455868105419986939507487431186282522069010101702637) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0c02577b716f2f44
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082P01AtanH3 = N3.frac (62311269568251270876744207301157036825000307495) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d555c69d8bf5969c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-760594672854697808241 : Int) * (62311269568251270876744207301157036825000307495 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-47393619692424962514778896357639610082694899476740554930127545066295 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082P01AtanDown ^ 2)) * q11EdgeS002G035082P01AtanH3) = N3.frac (-47393619692424962514778896357639610082694899476740554930127545066295) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-47393619692424962514778896357639610082694899476740554930127545066295 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (32977686195467463414455868105419986939507487431186282522069010101702637 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G035082P01AtanDown ^ 2)) * q11EdgeS002G035082P01AtanH3)) = N3.frac (32977686195467463414455868105419986939507487431186282522069010101702637) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (32977686195467463414455868105419986939507487431186282522069010101702637 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (32977686195467463414455868105419986939507487431186282522069010101702637 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G035082P01AtanDown ^ 2)) * q11EdgeS002G035082P01AtanH3)) = q11EdgeS002G035082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082P01AtanDown ^ 2) 2 3 q11EdgeS002G035082P01AtanH3 q11EdgeS002G035082P01AtanH2 q11EdgeS002G035082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_aa30f059ab0bbb75 : q11EdgeS002G035082P01AtanH1 = N3.frac (12472893656890394913410078688755128088915578041339389859662976620577390229111082721051037741609) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G035082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P01AtanH1_exact : hsum (-q11EdgeS002G035082P01AtanDown ^ 2) 1 5 = q11EdgeS002G035082P01AtanH1 := by
  have hBridge1 : q11EdgeS002G035082P01AtanDown = N3.frac (27578880921) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27578880921 : Int) * (27578880921 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (760594672854697808241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G035082P01AtanDown * q11EdgeS002G035082P01AtanDown) = N3.frac (760594672854697808241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P01AtanDown ^ 2) = (q11EdgeS002G035082P01AtanDown * q11EdgeS002G035082P01AtanDown) := pow_two q11EdgeS002G035082P01AtanDown
  have hBridge8 : (q11EdgeS002G035082P01AtanDown ^ 2) = N3.frac (760594672854697808241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P01AtanDown ^ 2)) = N3.frac (-760594672854697808241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (760594672854697808241) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P01AtanH1 = N3.frac (12472893656890394913410078688755128088915578041339389859662976620577390229111082721051037741609) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_aa30f059ab0bbb75
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082P01AtanH2 = N3.frac (32977686195467463414455868105419986939507487431186282522069010101702637) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0c02577b716f2f44
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-760594672854697808241 : Int) * (32977686195467463414455868105419986939507487431186282522069010101702637 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-25082652443346459334515583948880461053822421214259148085216182481866192477023796346230031517 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082P01AtanDown ^ 2)) * q11EdgeS002G035082P01AtanH2) = N3.frac (-25082652443346459334515583948880461053822421214259148085216182481866192477023796346230031517) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-25082652443346459334515583948880461053822421214259148085216182481866192477023796346230031517 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12472893656890394913410078688755128088915578041339389859662976620577390229111082721051037741609 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G035082P01AtanDown ^ 2)) * q11EdgeS002G035082P01AtanH2)) = N3.frac (12472893656890394913410078688755128088915578041339389859662976620577390229111082721051037741609) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12472893656890394913410078688755128088915578041339389859662976620577390229111082721051037741609 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12472893656890394913410078688755128088915578041339389859662976620577390229111082721051037741609 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G035082P01AtanDown ^ 2)) * q11EdgeS002G035082P01AtanH2)) = q11EdgeS002G035082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082P01AtanDown ^ 2) 1 4 q11EdgeS002G035082P01AtanH2 q11EdgeS002G035082P01AtanH1 q11EdgeS002G035082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9d3fa43afb37c351 : q11EdgeS002G035082P01AtanH0 = N3.frac (944948501943904160935436769342430898527522865493445378717704192726880715038495540569647884164253787121276225087157837) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G035082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P01AtanH0_exact : hsum (-q11EdgeS002G035082P01AtanDown ^ 2) 0 6 = q11EdgeS002G035082P01AtanH0 := by
  have hBridge1 : q11EdgeS002G035082P01AtanDown = N3.frac (27578880921) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27578880921 : Int) * (27578880921 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (760594672854697808241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G035082P01AtanDown * q11EdgeS002G035082P01AtanDown) = N3.frac (760594672854697808241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P01AtanDown ^ 2) = (q11EdgeS002G035082P01AtanDown * q11EdgeS002G035082P01AtanDown) := pow_two q11EdgeS002G035082P01AtanDown
  have hBridge8 : (q11EdgeS002G035082P01AtanDown ^ 2) = N3.frac (760594672854697808241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P01AtanDown ^ 2)) = N3.frac (-760594672854697808241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (760594672854697808241) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P01AtanH0 = N3.frac (944948501943904160935436769342430898527522865493445378717704192726880715038495540569647884164253787121276225087157837) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9d3fa43afb37c351
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082P01AtanH1 = N3.frac (12472893656890394913410078688755128088915578041339389859662976620577390229111082721051037741609) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_aa30f059ab0bbb75
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-760594672854697808241 : Int) * (12472893656890394913410078688755128088915578041339389859662976620577390229111082721051037741609 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-3162272156837995110027633067274808657208360702129431729801617312781965088156089767507897593914495485633260929599923 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082P01AtanDown ^ 2)) * q11EdgeS002G035082P01AtanH1) = N3.frac (-3162272156837995110027633067274808657208360702129431729801617312781965088156089767507897593914495485633260929599923) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-3162272156837995110027633067274808657208360702129431729801617312781965088156089767507897593914495485633260929599923 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (944948501943904160935436769342430898527522865493445378717704192726880715038495540569647884164253787121276225087157837 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G035082P01AtanDown ^ 2)) * q11EdgeS002G035082P01AtanH1)) = N3.frac (944948501943904160935436769342430898527522865493445378717704192726880715038495540569647884164253787121276225087157837) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (944948501943904160935436769342430898527522865493445378717704192726880715038495540569647884164253787121276225087157837 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (944948501943904160935436769342430898527522865493445378717704192726880715038495540569647884164253787121276225087157837 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G035082P01AtanDown ^ 2)) * q11EdgeS002G035082P01AtanH1)) = q11EdgeS002G035082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082P01AtanDown ^ 2) 0 5 q11EdgeS002G035082P01AtanH1 q11EdgeS002G035082P01AtanH0 q11EdgeS002G035082P01AtanH1_exact hBridge33
theorem q11EdgeS002G035082P01AtanP0_exact : (q11EdgeS002G035082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G035082P01AtanP0 := by
  have hBridge1 : q11EdgeS002G035082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G035082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_47630d4a2173fa4d : q11EdgeS002G035082P01AtanP1 = N3.frac (760594672854697808241) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G035082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P01AtanP1_exact : (q11EdgeS002G035082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G035082P01AtanP1 := by
  have hBridge1 : q11EdgeS002G035082P01AtanP1 = N3.frac (760594672854697808241) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_47630d4a2173fa4d
  have hBridge2 : q11EdgeS002G035082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G035082P01AtanDown = N3.frac (27578880921) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27578880921 : Int) * (27578880921 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (760594672854697808241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G035082P01AtanDown * q11EdgeS002G035082P01AtanDown) = N3.frac (760594672854697808241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P01AtanDown ^ 2) = (q11EdgeS002G035082P01AtanDown * q11EdgeS002G035082P01AtanDown) := pow_two q11EdgeS002G035082P01AtanDown
  have hBridge10 : (q11EdgeS002G035082P01AtanDown ^ 2) = N3.frac (760594672854697808241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (760594672854697808241 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (760594672854697808241 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P01AtanP0 * (q11EdgeS002G035082P01AtanDown ^ 2)) = N3.frac (760594672854697808241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (760594672854697808241 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (760594672854697808241 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082P01AtanP0 * (q11EdgeS002G035082P01AtanDown ^ 2)) = q11EdgeS002G035082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P01AtanDown ^ 2) 0 q11EdgeS002G035082P01AtanP0 q11EdgeS002G035082P01AtanP1 q11EdgeS002G035082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_97c19b567ed176e1 : q11EdgeS002G035082P01AtanP2 = N3.frac (578504256374944782966872927315969207514081) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G035082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P01AtanP2_exact : (q11EdgeS002G035082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G035082P01AtanP2 := by
  have hBridge1 : q11EdgeS002G035082P01AtanP2 = N3.frac (578504256374944782966872927315969207514081) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_97c19b567ed176e1
  have hBridge2 : q11EdgeS002G035082P01AtanP1 = N3.frac (760594672854697808241) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_47630d4a2173fa4d
  have hBridge3 : q11EdgeS002G035082P01AtanDown = N3.frac (27578880921) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27578880921 : Int) * (27578880921 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (760594672854697808241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G035082P01AtanDown * q11EdgeS002G035082P01AtanDown) = N3.frac (760594672854697808241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P01AtanDown ^ 2) = (q11EdgeS002G035082P01AtanDown * q11EdgeS002G035082P01AtanDown) := pow_two q11EdgeS002G035082P01AtanDown
  have hBridge10 : (q11EdgeS002G035082P01AtanDown ^ 2) = N3.frac (760594672854697808241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (760594672854697808241 : Int) * (760594672854697808241 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (578504256374944782966872927315969207514081 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P01AtanP1 * (q11EdgeS002G035082P01AtanDown ^ 2)) = N3.frac (578504256374944782966872927315969207514081) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (578504256374944782966872927315969207514081 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (578504256374944782966872927315969207514081 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082P01AtanP1 * (q11EdgeS002G035082P01AtanDown ^ 2)) = q11EdgeS002G035082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P01AtanDown ^ 2) 1 q11EdgeS002G035082P01AtanP1 q11EdgeS002G035082P01AtanP2 q11EdgeS002G035082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4fb815c15314b9c7 : q11EdgeS002G035082P01AtanP3 = N3.frac (440007255622551356200554758926753160037790954117362738845341521) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G035082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P01AtanP3_exact : (q11EdgeS002G035082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G035082P01AtanP3 := by
  have hBridge1 : q11EdgeS002G035082P01AtanP3 = N3.frac (440007255622551356200554758926753160037790954117362738845341521) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4fb815c15314b9c7
  have hBridge2 : q11EdgeS002G035082P01AtanP2 = N3.frac (578504256374944782966872927315969207514081) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_97c19b567ed176e1
  have hBridge3 : q11EdgeS002G035082P01AtanDown = N3.frac (27578880921) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27578880921 : Int) * (27578880921 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (760594672854697808241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G035082P01AtanDown * q11EdgeS002G035082P01AtanDown) = N3.frac (760594672854697808241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P01AtanDown ^ 2) = (q11EdgeS002G035082P01AtanDown * q11EdgeS002G035082P01AtanDown) := pow_two q11EdgeS002G035082P01AtanDown
  have hBridge10 : (q11EdgeS002G035082P01AtanDown ^ 2) = N3.frac (760594672854697808241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (578504256374944782966872927315969207514081 : Int) * (760594672854697808241 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (440007255622551356200554758926753160037790954117362738845341521 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P01AtanP2 * (q11EdgeS002G035082P01AtanDown ^ 2)) = N3.frac (440007255622551356200554758926753160037790954117362738845341521) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (440007255622551356200554758926753160037790954117362738845341521 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (440007255622551356200554758926753160037790954117362738845341521 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082P01AtanP2 * (q11EdgeS002G035082P01AtanDown ^ 2)) = q11EdgeS002G035082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P01AtanDown ^ 2) 2 q11EdgeS002G035082P01AtanP2 q11EdgeS002G035082P01AtanP3 q11EdgeS002G035082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_75979cd19ec92cf1 : q11EdgeS002G035082P01AtanP4 = N3.frac (334667174643927841563248181201009129466905173694183199072540320467250381071813274561) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G035082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P01AtanP4_exact : (q11EdgeS002G035082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G035082P01AtanP4 := by
  have hBridge1 : q11EdgeS002G035082P01AtanP4 = N3.frac (334667174643927841563248181201009129466905173694183199072540320467250381071813274561) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_75979cd19ec92cf1
  have hBridge2 : q11EdgeS002G035082P01AtanP3 = N3.frac (440007255622551356200554758926753160037790954117362738845341521) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4fb815c15314b9c7
  have hBridge3 : q11EdgeS002G035082P01AtanDown = N3.frac (27578880921) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27578880921 : Int) * (27578880921 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (760594672854697808241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G035082P01AtanDown * q11EdgeS002G035082P01AtanDown) = N3.frac (760594672854697808241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P01AtanDown ^ 2) = (q11EdgeS002G035082P01AtanDown * q11EdgeS002G035082P01AtanDown) := pow_two q11EdgeS002G035082P01AtanDown
  have hBridge10 : (q11EdgeS002G035082P01AtanDown ^ 2) = N3.frac (760594672854697808241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (440007255622551356200554758926753160037790954117362738845341521 : Int) * (760594672854697808241 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (334667174643927841563248181201009129466905173694183199072540320467250381071813274561 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P01AtanP3 * (q11EdgeS002G035082P01AtanDown ^ 2)) = N3.frac (334667174643927841563248181201009129466905173694183199072540320467250381071813274561) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (334667174643927841563248181201009129466905173694183199072540320467250381071813274561 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (334667174643927841563248181201009129466905173694183199072540320467250381071813274561 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082P01AtanP3 * (q11EdgeS002G035082P01AtanDown ^ 2)) = q11EdgeS002G035082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P01AtanDown ^ 2) 3 q11EdgeS002G035082P01AtanP3 q11EdgeS002G035082P01AtanP4 q11EdgeS002G035082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5879fccf612c4e61 : q11EdgeS002G035082P01AtanP5 = N3.frac (254546070213504314103839813418644228545118397453825559308291298710589186204649479731820577182895861457201) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G035082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P01AtanP5_exact : (q11EdgeS002G035082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G035082P01AtanP5 := by
  have hBridge1 : q11EdgeS002G035082P01AtanP5 = N3.frac (254546070213504314103839813418644228545118397453825559308291298710589186204649479731820577182895861457201) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5879fccf612c4e61
  have hBridge2 : q11EdgeS002G035082P01AtanP4 = N3.frac (334667174643927841563248181201009129466905173694183199072540320467250381071813274561) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_75979cd19ec92cf1
  have hBridge3 : q11EdgeS002G035082P01AtanDown = N3.frac (27578880921) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27578880921 : Int) * (27578880921 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (760594672854697808241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G035082P01AtanDown * q11EdgeS002G035082P01AtanDown) = N3.frac (760594672854697808241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P01AtanDown ^ 2) = (q11EdgeS002G035082P01AtanDown * q11EdgeS002G035082P01AtanDown) := pow_two q11EdgeS002G035082P01AtanDown
  have hBridge10 : (q11EdgeS002G035082P01AtanDown ^ 2) = N3.frac (760594672854697808241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (334667174643927841563248181201009129466905173694183199072540320467250381071813274561 : Int) * (760594672854697808241 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (254546070213504314103839813418644228545118397453825559308291298710589186204649479731820577182895861457201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P01AtanP4 * (q11EdgeS002G035082P01AtanDown ^ 2)) = N3.frac (254546070213504314103839813418644228545118397453825559308291298710589186204649479731820577182895861457201) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (254546070213504314103839813418644228545118397453825559308291298710589186204649479731820577182895861457201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (254546070213504314103839813418644228545118397453825559308291298710589186204649479731820577182895861457201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082P01AtanP4 * (q11EdgeS002G035082P01AtanDown ^ 2)) = q11EdgeS002G035082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P01AtanDown ^ 2) 4 q11EdgeS002G035082P01AtanP4 q11EdgeS002G035082P01AtanP5 q11EdgeS002G035082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_dc9d0ccddf74375b : q11EdgeS002G035082P01AtanP6 = N3.frac (193606385000489252064236849012244818306036968215815068910937387764777134034784302738464463475723361538081903613891283126593441) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G035082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P01AtanP6_exact : (q11EdgeS002G035082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G035082P01AtanP6 := by
  have hBridge1 : q11EdgeS002G035082P01AtanP6 = N3.frac (193606385000489252064236849012244818306036968215815068910937387764777134034784302738464463475723361538081903613891283126593441) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_dc9d0ccddf74375b
  have hBridge2 : q11EdgeS002G035082P01AtanP5 = N3.frac (254546070213504314103839813418644228545118397453825559308291298710589186204649479731820577182895861457201) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5879fccf612c4e61
  have hBridge3 : q11EdgeS002G035082P01AtanDown = N3.frac (27578880921) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27578880921 : Int) * (27578880921 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (760594672854697808241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G035082P01AtanDown * q11EdgeS002G035082P01AtanDown) = N3.frac (760594672854697808241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P01AtanDown ^ 2) = (q11EdgeS002G035082P01AtanDown * q11EdgeS002G035082P01AtanDown) := pow_two q11EdgeS002G035082P01AtanDown
  have hBridge10 : (q11EdgeS002G035082P01AtanDown ^ 2) = N3.frac (760594672854697808241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (254546070213504314103839813418644228545118397453825559308291298710589186204649479731820577182895861457201 : Int) * (760594672854697808241 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (193606385000489252064236849012244818306036968215815068910937387764777134034784302738464463475723361538081903613891283126593441 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P01AtanP5 * (q11EdgeS002G035082P01AtanDown ^ 2)) = N3.frac (193606385000489252064236849012244818306036968215815068910937387764777134034784302738464463475723361538081903613891283126593441) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (193606385000489252064236849012244818306036968215815068910937387764777134034784302738464463475723361538081903613891283126593441 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (193606385000489252064236849012244818306036968215815068910937387764777134034784302738464463475723361538081903613891283126593441 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082P01AtanP5 * (q11EdgeS002G035082P01AtanDown ^ 2)) = q11EdgeS002G035082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P01AtanDown ^ 2) 5 q11EdgeS002G035082P01AtanP5 q11EdgeS002G035082P01AtanP6 q11EdgeS002G035082P01AtanP5_exact hBridge19
def q11EdgeS002G035082P01AtanSeries : QI := ⟨((25598104241782336140966866670429116870465402308893406847728679278563986257599731677504825946759376741494282519367807193293446603797334700128904305428551 : Rat) / (5005 * 2 ^ 494)), ((25598104242019268495660090275289129627564357617700085583735063825356481354757445779295299278428223235605247353527122020228780416502271430872425504192441 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS002G035082P01AtanShifted : QI := ⟨((25598104241782336140966866670429116870465402308893406847728679278563986257599731677504825946759376741494282519367807193293446603797334700128904305428551 : Rat) / (5005 * 2 ^ 494)), ((25598104242019268495660090275289129627564357617700085583735063825356481354757445779295299278428223235605247353527122020228780416502271430872425504192441 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS002G035082P01AtanPositive : QI := ⟨((7181340513666532789542591382400441365235953137329022628818830731952218157765160923441647393591676054105432357534663831540296959701247103011890273272040930901462806507 : Rat) / (95462799072265625 * 2 ^ 494)), ((7181340513671051915594936095216215378859969545035384073974162247680735744525357927819845791192873164626944264947267895425676483718643118401032017219889531635088560149 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS002G035082P01AtanValue : QI := ⟨((1617161242315 : Rat) / 1099511627776), ((1617161242317 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b3e40607b54ec980 : q11EdgeS002G035082P01AtanSeries.lo = N3.frac (25598104241782336140966866670429116870465402308893406847728679278563986257599731677504825946759376741494282519367807193293446603797334700128904305428551) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G035082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_02455e234a02cfe9 : q11EdgeS002G035082P01AtanSeries.hi = N3.frac (25598104242019268495660090275289129627564357617700085583735063825356481354757445779295299278428223235605247353527122020228780416502271430872425504192441) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G035082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P01AtanSeries_exact : atser q11EdgeS002G035082P01AtanRatio = q11EdgeS002G035082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G035082P01AtanRatio q11EdgeS002G035082P01AtanDown q11EdgeS002G035082P01AtanUp q11EdgeS002G035082P01AtanH0 q11EdgeS002G035082P01AtanP6 q11EdgeS002G035082P01AtanSeries
    q11EdgeS002G035082P01AtanDown_exact q11EdgeS002G035082P01AtanUp_exact q11EdgeS002G035082P01AtanH0_exact q11EdgeS002G035082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082P01AtanDown = N3.frac (27578880921) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G035082P01AtanUp = N3.frac (110315523685) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G035082P01AtanH0 = N3.frac (944948501943904160935436769342430898527522865493445378717704192726880715038495540569647884164253787121276225087157837) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9d3fa43afb37c351
  have hBridge7 : q11EdgeS002G035082P01AtanP6 = N3.frac (193606385000489252064236849012244818306036968215815068910937387764777134034784302738464463475723361538081903613891283126593441) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_dc9d0ccddf74375b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (27578880921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27578880921 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G035082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (27578880921 : Int) * (944948501943904160935436769342430898527522865493445378717704192726880715038495540569647884164253787121276225087157837 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (26060622211588269876274830630819845223161587348548430005673311605717077515818002444359843504265556799840960397227118832954927877 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G035082P01AtanDown * q11EdgeS002G035082P01AtanH0) = N3.frac (26060622211588269876274830630819845223161587348548430005673311605717077515818002444359843504265556799840960397227118832954927877) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (27578880921 : Int) * (193606385000489252064236849012244818306036968215815068910937387764777134034784302738464463475723361538081903613891283126593441 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (5339447437473773609419941501648956314961474481847825614452151371651590937648972557144125644587128362196592226512507258788217077718639161 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G035082P01AtanDown * q11EdgeS002G035082P01AtanP6) = N3.frac (5339447437473773609419941501648956314961474481847825614452151371651590937648972557144125644587128362196592226512507258788217077718639161) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5339447437473773609419941501648956314961474481847825614452151371651590937648972557144125644587128362196592226512507258788217077718639161 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (5339447437473773609419941501648956314961474481847825614452151371651590937648972557144125644587128362196592226512507258788217077718639161 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G035082P01AtanDown * q11EdgeS002G035082P01AtanP6) / (13 : Rat)) = N3.frac (5339447437473773609419941501648956314961474481847825614452151371651590937648972557144125644587128362196592226512507258788217077718639161) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((26060622211588269876274830630819845223161587348548430005673311605717077515818002444359843504265556799840960397227118832954927877 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (5339447437473773609419941501648956314961474481847825614452151371651590937648972557144125644587128362196592226512507258788217077718639161 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (25598104241782336140966866670429116870465402308893406847728679278563986257599731677504825946759376741494282519367807193293446603797334700128904305428551 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G035082P01AtanDown * q11EdgeS002G035082P01AtanH0) - ((q11EdgeS002G035082P01AtanDown * q11EdgeS002G035082P01AtanP6) / (13 : Rat))) = N3.frac (25598104241782336140966866670429116870465402308893406847728679278563986257599731677504825946759376741494282519367807193293446603797334700128904305428551) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((26060622211588269876274830630819845223161587348548430005673311605717077515818002444359843504265556799840960397227118832954927877 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (5339447437473773609419941501648956314961474481847825614452151371651590937648972557144125644587128362196592226512507258788217077718639161 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (25598104241786447515493721476108370225421672005255927183079702104287114414155903402526815655628377718240614608206698569307861234386601627278747657582521 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G035082P01AtanDown * q11EdgeS002G035082P01AtanH0) + ((q11EdgeS002G035082P01AtanDown * q11EdgeS002G035082P01AtanP6) / (13 : Rat))) = N3.frac (25598104241786447515493721476108370225421672005255927183079702104287114414155903402526815655628377718240614608206698569307861234386601627278747657582521) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((110315523685 : Int) * 274877906944 - (27578880921 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G035082P01AtanUp - q11EdgeS002G035082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((25598104241786447515493721476108370225421672005255927183079702104287114414155903402526815655628377718240614608206698569307861234386601627278747657582521 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (25598104242019268495660090275289129627564357617700085583735063825356481354757445779295299278428223235605247353527122020228780416502271430872425504192441 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G035082P01AtanDown * q11EdgeS002G035082P01AtanH0) + ((q11EdgeS002G035082P01AtanDown * q11EdgeS002G035082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G035082P01AtanUp - q11EdgeS002G035082P01AtanDown)) = N3.frac (25598104242019268495660090275289129627564357617700085583735063825356481354757445779295299278428223235605247353527122020228780416502271430872425504192441) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G035082P01AtanSeries.lo = N3.frac (25598104241782336140966866670429116870465402308893406847728679278563986257599731677504825946759376741494282519367807193293446603797334700128904305428551) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b3e40607b54ec980
  have hBridge52 : q11EdgeS002G035082P01AtanSeries.hi = N3.frac (25598104242019268495660090275289129627564357617700085583735063825356481354757445779295299278428223235605247353527122020228780416502271430872425504192441) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_02455e234a02cfe9
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (25598104241782336140966866670429116870465402308893406847728679278563986257599731677504825946759376741494282519367807193293446603797334700128904305428551 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (25598104241782336140966866670429116870465402308893406847728679278563986257599731677504825946759376741494282519367807193293446603797334700128904305428551 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G035082P01AtanDown * q11EdgeS002G035082P01AtanH0) - ((q11EdgeS002G035082P01AtanDown * q11EdgeS002G035082P01AtanP6) / (13 : Rat))) = q11EdgeS002G035082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (25598104242019268495660090275289129627564357617700085583735063825356481354757445779295299278428223235605247353527122020228780416502271430872425504192441 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (25598104242019268495660090275289129627564357617700085583735063825356481354757445779295299278428223235605247353527122020228780416502271430872425504192441 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G035082P01AtanDown * q11EdgeS002G035082P01AtanH0) + ((q11EdgeS002G035082P01AtanDown * q11EdgeS002G035082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G035082P01AtanUp - q11EdgeS002G035082P01AtanDown)) = q11EdgeS002G035082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_24a69e959fc2f4c2 : q11EdgeS002G035082P01AtanShifted.lo = N3.frac (25598104241782336140966866670429116870465402308893406847728679278563986257599731677504825946759376741494282519367807193293446603797334700128904305428551) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G035082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6962d337e4e63577 : q11EdgeS002G035082P01AtanShifted.hi = N3.frac (25598104242019268495660090275289129627564357617700085583735063825356481354757445779295299278428223235605247353527122020228780416502271430872425504192441) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G035082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P01AtanShifted_exact : atanS q11EdgeS002G035082P01AtanReduced = q11EdgeS002G035082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G035082P01AtanReduced q11EdgeS002G035082P01AtanRatio q11EdgeS002G035082P01AtanIndex q11EdgeS002G035082P01AtanSeries q11EdgeS002G035082P01AtanShifted
    q11EdgeS002G035082P01AtanIndex_exact q11EdgeS002G035082P01AtanRatio_exact q11EdgeS002G035082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082P01AtanSeries.lo = N3.frac (25598104241782336140966866670429116870465402308893406847728679278563986257599731677504825946759376741494282519367807193293446603797334700128904305428551) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b3e40607b54ec980
  have hBridge5 : q11EdgeS002G035082P01AtanSeries.hi = N3.frac (25598104242019268495660090275289129627564357617700085583735063825356481354757445779295299278428223235605247353527122020228780416502271430872425504192441) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_02455e234a02cfe9
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (25598104241782336140966866670429116870465402308893406847728679278563986257599731677504825946759376741494282519367807193293446603797334700128904305428551 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (25598104241782336140966866670429116870465402308893406847728679278563986257599731677504825946759376741494282519367807193293446603797334700128904305428551 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G035082P01AtanSeries.lo) = N3.frac (25598104241782336140966866670429116870465402308893406847728679278563986257599731677504825946759376741494282519367807193293446603797334700128904305428551) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (25598104242019268495660090275289129627564357617700085583735063825356481354757445779295299278428223235605247353527122020228780416502271430872425504192441 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (25598104242019268495660090275289129627564357617700085583735063825356481354757445779295299278428223235605247353527122020228780416502271430872425504192441 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G035082P01AtanSeries.hi) = N3.frac (25598104242019268495660090275289129627564357617700085583735063825356481354757445779295299278428223235605247353527122020228780416502271430872425504192441) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G035082P01AtanShifted.lo = N3.frac (25598104241782336140966866670429116870465402308893406847728679278563986257599731677504825946759376741494282519367807193293446603797334700128904305428551) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_24a69e959fc2f4c2
  have hBridge17 : q11EdgeS002G035082P01AtanShifted.hi = N3.frac (25598104242019268495660090275289129627564357617700085583735063825356481354757445779295299278428223235605247353527122020228780416502271430872425504192441) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6962d337e4e63577
  have hInt18 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (25598104241782336140966866670429116870465402308893406847728679278563986257599731677504825946759376741494282519367807193293446603797334700128904305428551 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (25598104241782336140966866670429116870465402308893406847728679278563986257599731677504825946759376741494282519367807193293446603797334700128904305428551 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G035082P01AtanSeries.lo) = q11EdgeS002G035082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (25598104242019268495660090275289129627564357617700085583735063825356481354757445779295299278428223235605247353527122020228780416502271430872425504192441 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (25598104242019268495660090275289129627564357617700085583735063825356481354757445779295299278428223235605247353527122020228780416502271430872425504192441 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G035082P01AtanSeries.hi) = q11EdgeS002G035082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G035082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_39550fc4608ed5fa : q11EdgeS002G035082P01AtanPositive.lo = N3.frac (7181340513666532789542591382400441365235953137329022628818830731952218157765160923441647393591676054105432357534663831540296959701247103011890273272040930901462806507) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G035082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7bf15d75db946947 : q11EdgeS002G035082P01AtanPositive.hi = N3.frac (7181340513671051915594936095216215378859969545035384073974162247680735744525357927819845791192873164626944264947267895425676483718643118401032017219889531635088560149) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G035082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P01AtanPositive_exact : atanP q11EdgeS002G035082P01AtanMagnitude = q11EdgeS002G035082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G035082P01AtanMagnitude q11EdgeS002G035082P01AtanReduced q11EdgeS002G035082P01AtanShifted q11EdgeS002G035082P01AtanPositive
    q11EdgeS002G035082P01AtanReduced_exact q11EdgeS002G035082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082P01AtanMagnitude = N3.frac (724020255190325987209) (72641954475000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (72641954475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72641954474999999999 rfl
  have hInt7 : (1 : Int) * 72641954475000000000 < (724020255190325987209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 651378300715325987208 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G035082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G035082P01AtanShifted.lo = N3.frac (25598104241782336140966866670429116870465402308893406847728679278563986257599731677504825946759376741494282519367807193293446603797334700128904305428551) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_24a69e959fc2f4c2
  have hBridge24 : q11EdgeS002G035082P01AtanShifted.hi = N3.frac (25598104242019268495660090275289129627564357617700085583735063825356481354757445779295299278428223235605247353527122020228780416502271430872425504192441) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6962d337e4e63577
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (25598104242019268495660090275289129627564357617700085583735063825356481354757445779295299278428223235605247353527122020228780416502271430872425504192441 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7181340513666532789542591382400441365235953137329022628818830731952218157765160923441647393591676054105432357534663831540296959701247103011890273272040930901462806507 : Int) * 100000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G035082P01AtanShifted.hi) = N3.frac (7181340513666532789542591382400441365235953137329022628818830731952218157765160923441647393591676054105432357534663831540296959701247103011890273272040930901462806507) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (25598104241782336140966866670429116870465402308893406847728679278563986257599731677504825946759376741494282519367807193293446603797334700128904305428551 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7181340513671051915594936095216215378859969545035384073974162247680735744525357927819845791192873164626944264947267895425676483718643118401032017219889531635088560149 : Int) * 200000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G035082P01AtanShifted.lo) = N3.frac (7181340513671051915594936095216215378859969545035384073974162247680735744525357927819845791192873164626944264947267895425676483718643118401032017219889531635088560149) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G035082P01AtanPositive.lo = N3.frac (7181340513666532789542591382400441365235953137329022628818830731952218157765160923441647393591676054105432357534663831540296959701247103011890273272040930901462806507) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_39550fc4608ed5fa
  have hBridge46 : q11EdgeS002G035082P01AtanPositive.hi = N3.frac (7181340513671051915594936095216215378859969545035384073974162247680735744525357927819845791192873164626944264947267895425676483718643118401032017219889531635088560149) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7bf15d75db946947
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7181340513666532789542591382400441365235953137329022628818830731952218157765160923441647393591676054105432357534663831540296959701247103011890273272040930901462806507 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7181340513666532789542591382400441365235953137329022628818830731952218157765160923441647393591676054105432357534663831540296959701247103011890273272040930901462806507 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G035082P01AtanShifted.hi) = q11EdgeS002G035082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7181340513671051915594936095216215378859969545035384073974162247680735744525357927819845791192873164626944264947267895425676483718643118401032017219889531635088560149 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7181340513671051915594936095216215378859969545035384073974162247680735744525357927819845791192873164626944264947267895425676483718643118401032017219889531635088560149 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G035082P01AtanShifted.lo) = q11EdgeS002G035082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G035082P01AtanValue_exact : atanI q11EdgeS002G035082P01AtanArgument = q11EdgeS002G035082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G035082P01AtanArgument q11EdgeS002G035082P01AtanMagnitude q11EdgeS002G035082P01AtanPositive q11EdgeS002G035082P01AtanValue
    q11EdgeS002G035082P01AtanMagnitude_exact q11EdgeS002G035082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082P01AtanArgument = N3.frac (724020255190325987209) (72641954475000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (72641954475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72641954474999999999 rfl
  have hInt7 : (0 : Int) * 72641954475000000000 ≤ (724020255190325987209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 724020255190325987209 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G035082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G035082P01AtanPositive.lo = N3.frac (7181340513666532789542591382400441365235953137329022628818830731952218157765160923441647393591676054105432357534663831540296959701247103011890273272040930901462806507) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_39550fc4608ed5fa
  have hBridge10 : q11EdgeS002G035082P01AtanPositive.hi = N3.frac (7181340513671051915594936095216215378859969545035384073974162247680735744525357927819845791192873164626944264947267895425676483718643118401032017219889531635088560149) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7bf15d75db946947
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1617161242315 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7181340513666532789542591382400441365235953137329022628818830731952218157765160923441647393591676054105432357534663831540296959701247103011890273272040930901462806507 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1656155553325091240838374915014227718100024643189698212037854333224583161863888807728151042518445794636075508319893751608140592265127139693131109165709442032894738432 rfl
  have hInt13 : (7181340513666532789542591382400441365235953137329022628818830731952218157765160923441647393591676054105432357534663831540296959701247103011890273272040930901462806507 : Int) * 1099511627776 < ((1617161242315 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3226454288653515358556904502209146456984892139322233228602795848939474823383900857491265221804297116506091301137181294514271007195759694043738369234290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS002G035082P01AtanPositive.lo) = N3.frac (1617161242315) 1099511627776 := root129_rdn_cert (1617161242315 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1617161242317 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7181340513671051915594936095216215378859969545035384073974162247680735744525357927819845791192873164626944264947267895425676483718643118401032017219889531635088560149 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1742377353284948810982029626893934827168651053624070794972922473208039626928018015275823453931036467292803440469154245392908814135825269646673076598469607343075098623 rfl
  have hInt17 : (7181340513671051915594936095216215378859969545035384073974162247680735744525357927819845791192873164626944264947267895425676483718643118401032017219889531635088560149 : Int) * 1099511627776 ≤ (1617161242317 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3140232488693657788413249790329439347916265728887860645667727708956018358319771649943592810391706443849363368987920800729502785325061564090196401801530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS002G035082P01AtanPositive.hi) = N3.frac (1617161242317) 1099511627776 := root129_rup_cert (1617161242317 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G035082P01AtanValue.lo = N3.frac (1617161242315) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G035082P01AtanValue.hi = N3.frac (1617161242317) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1617161242315 : Int) * 1099511627776 = (1617161242315 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G035082P01AtanPositive.lo) = q11EdgeS002G035082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1617161242317 : Int) * 1099511627776 = (1617161242317 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G035082P01AtanPositive.hi) = q11EdgeS002G035082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G035082P01 : EV := ⟨⟨((-164316856537 : Rat) / 549755813888), ((-328633713071 : Rat) / 1099511627776)⟩, ⟨((1547746287797 : Rat) / 2199023255552), ((1547746287799 : Rat) / 2199023255552)⟩, ⟨((1617161242315 : Rat) / 1099511627776), ((1617161242317 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G035082P01AtU_exact : edge q11EdgeS002G035082P01U q11EdgeS002G035082Y = q11EdgeS002G035082P01 := by
  refine q11Edge082_exact q11EdgeS002G035082P01U q11EdgeS002G035082Y q11EdgeS002G035082P01LogArgument q11EdgeS002G035082P01AtanArgument q11EdgeS002G035082P01LogValue q11EdgeS002G035082P01AtanValue q11EdgeS002G035082P01
    q11EdgeS002G035082P01LogArgument_exact q11EdgeS002G035082P01AtanArgument_exact q11EdgeS002G035082P01LogValue_exact q11EdgeS002G035082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082P01U = N3.frac (5068141786332281910463) (2519722417493751122500) := rfl
  have hBridge5 : q11EdgeS002G035082Y = N3.frac (203397472530000000) (1007888966997500449) := rfl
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
  have hInt17 : 0 < (2519722417493751122500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2519722417493751122499 rfl
  have hInt18 : (0 : Int) * 2519722417493751122500 ≤ (5068141786332281910463 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5068141786332281910463 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G035082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1007888966997500449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1007888966997500448 rfl
  have hInt22 : (0 : Int) * 1007888966997500449 ≤ (203397472530000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 203397472530000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G035082P01LogValue.lo = N3.frac (1547746287797) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G035082P01LogValue.hi = N3.frac (1547746287799) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1547746287797 : Int) * (2199023255552 : Int) = (1547746287797 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P01LogValue.lo) = N3.frac (1547746287797) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1547746287799 : Int) * (2199023255552 : Int) = (1547746287799 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P01LogValue.hi) = N3.frac (1547746287799) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G035082P01AtanValue.lo = N3.frac (1617161242315) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G035082P01AtanValue.hi = N3.frac (1617161242317) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1547746287797 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-651276967755 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P01LogValue.lo) - (1 : Rat)) = N3.frac (-651276967755) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2519722417493751122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1108185638720892862003280871424000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5068141786332281910463 : Int) * (-651276967755 : Int) * (1108185638720892862003280871424000 : Int) = (-660152802950979533103236209624113 : Int) * 2519722417493751122500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G035082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P01LogValue.lo) - (1 : Rat))) = N3.frac (-660152802950979533103236209624113) (1108185638720892862003280871424000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8657700302506975484400631808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (203397472530000000 : Int) * (1617161242315 : Int) * (8657700302506975484400631808 : Int) = (2569738354377702235210546875 : Int) * 1007888966997500449 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G035082Y * q11EdgeS002G035082P01AtanValue.lo) = N3.frac (2569738354377702235210546875) (8657700302506975484400631808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1108185638720892862003280871424000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8657700302506975484400631808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1108185638720892862003280871424000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-660152802950979533103236209624113 : Int) * 8657700302506975484400631808 + (2569738354377702235210546875 : Int) * 1108185638720892862003280871424000) * (1108185638720892862003280871424000 : Int) = (-331226293590633646996286209624113 : Int) * 1108185638720892862003280871424000 * 8657700302506975484400631808 := rfl
  have hBridge57 : ((q11EdgeS002G035082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082P01AtanValue.lo)) = N3.frac (-331226293590633646996286209624113) (1108185638720892862003280871424000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1547746287799 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-651276967753 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P01LogValue.hi) - (1 : Rat)) = N3.frac (-651276967753) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2519722417493751122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5540928193604464310016404357120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5068141786332281910463 : Int) * (-651276967753 : Int) * (5540928193604464310016404357120000 : Int) = (-3300764014744761381943516484299639 : Int) * 2519722417493751122500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G035082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P01LogValue.hi) - (1 : Rat))) = N3.frac (-3300764014744761381943516484299639) (5540928193604464310016404357120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8657700302506975484400631808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (203397472530000000 : Int) * (1617161242317 : Int) * (8657700302506975484400631808 : Int) = (2569738354380880320718828125 : Int) * 1007888966997500449 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G035082Y * q11EdgeS002G035082P01AtanValue.hi) = N3.frac (2569738354380880320718828125) (8657700302506975484400631808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5540928193604464310016404357120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8657700302506975484400631808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5540928193604464310016404357120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3300764014744761381943516484299639 : Int) * 8657700302506975484400631808 + (2569738354380880320718828125 : Int) * 5540928193604464310016404357120000) * (5540928193604464310016404357120000 : Int) = (-1656131467940997976683466484299639 : Int) * 5540928193604464310016404357120000 * 8657700302506975484400631808 := rfl
  have hBridge77 : ((q11EdgeS002G035082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082P01AtanValue.hi)) = N3.frac (-1656131467940997976683466484299639) (5540928193604464310016404357120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1108185638720892862003280871424000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-328633713074 : Int) * 1108185638720892862003280871424000 ≤ (-331226293590633646996286209624113 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80452184518859375597860067213312 rfl
  have hInt80 : (-331226293590633646996286209624113 : Int) * 1099511627776 < ((-328633713074 : Int)+1) * 1108185638720892862003280871424000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1027733454202033486405420804210687 rfl
  have hBridge81 : (rdn ((q11EdgeS002G035082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082P01AtanValue.lo))) = N3.frac (-328633713074) 1099511627776 := root129_rdn_cert (-328633713074 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5540928193604464310016404357120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-328633713071 : Int)-1) * 5540928193604464310016404357120000 < (-1656131467940997976683466484299639 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2701745047034757052268676053467135 rfl
  have hInt84 : (-1656131467940997976683466484299639 : Int) * 1099511627776 ≤ (-328633713071 : Int) * 5540928193604464310016404357120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2839183146569707257747728303652864 rfl
  have hBridge85 : (rup ((q11EdgeS002G035082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082P01AtanValue.hi))) = N3.frac (-328633713071) 1099511627776 := root129_rup_cert (-328633713071 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G035082P01.g.lo = N3.frac (-164316856537) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-328633713074 : Int) * 549755813888 = (-164316856537 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G035082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082P01AtanValue.lo))) = q11EdgeS002G035082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G035082P01.g.hi = N3.frac (-328633713071) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-328633713071 : Int) * 1099511627776 = (-328633713071 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G035082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082P01AtanValue.hi))) = q11EdgeS002G035082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G035082P01.l.lo = N3.frac (1547746287797) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1547746287797 : Int) * 2199023255552 = (1547746287797 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P01LogValue.lo) = q11EdgeS002G035082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G035082P01.l.hi = N3.frac (1547746287799) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1547746287799 : Int) * 2199023255552 = (1547746287799 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P01LogValue.hi) = q11EdgeS002G035082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G035082P01.a.lo = N3.frac (1617161242315) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1617161242315 : Int) * 1099511627776 = (1617161242315 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G035082P01AtanValue.lo = q11EdgeS002G035082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G035082P01.a.hi = N3.frac (1617161242317) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1617161242317 : Int) * 1099511627776 = (1617161242317 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G035082P01AtanValue.hi = q11EdgeS002G035082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G035082P01_exact : edge (q11EdgeS002G035082X - pinnedEdge 1) q11EdgeS002G035082Y = q11EdgeS002G035082P01 := by
  rw [q11EdgeS002G035082P01U_exact]
  exact q11EdgeS002G035082P01AtU_exact

end Li2Lean.P0.Q11Data
end
