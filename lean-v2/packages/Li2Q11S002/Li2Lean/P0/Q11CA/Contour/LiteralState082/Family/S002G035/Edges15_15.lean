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
def q11EdgeS002G035082E2U : Rat := ((1947185715809872672801 : Rat) / 5039444834987502245000)
def q11EdgeS002G035082E2LogArgument : Rat := ((4825795507643808839572346221579835605185601 : Rat) / 25396004244882213731232465343880040025000000)
def q11EdgeS002G035082E2AtanArgument : Rat := ((1947185715809872672801 : Rat) / 1016987362650000000000)
theorem q11EdgeS002G035082E2U_exact : q11EdgeS002G035082X - 2 = q11EdgeS002G035082E2U := by
  have hBridge1 : q11EdgeS002G035082X = N3.frac (12026075385784877162801) (5039444834987502245000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12026075385784877162801 : Int) * 1 - (2 : Int) * 5039444834987502245000) * (5039444834987502245000 : Int) = (1947185715809872672801 : Int) * 5039444834987502245000 * 1 := rfl
  have hBridge7 : (q11EdgeS002G035082X - (2 : Rat)) = N3.frac (1947185715809872672801) (5039444834987502245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G035082E2U = N3.frac (1947185715809872672801) (5039444834987502245000) := rfl
  have hInt9 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1947185715809872672801 : Int) * 5039444834987502245000 = (1947185715809872672801 : Int) * 5039444834987502245000 := rfl
  have hBridge12 : (q11EdgeS002G035082X - (2 : Rat)) = q11EdgeS002G035082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G035082E2LogArgument_exact : q11EdgeS002G035082E2U ^ 2 + q11EdgeS002G035082Y ^ 2 = q11EdgeS002G035082E2LogArgument := by
  have hBridge1 : q11EdgeS002G035082E2U = N3.frac (1947185715809872672801) (5039444834987502245000) := rfl
  have hInt2 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1947185715809872672801 : Int) * (1947185715809872672801 : Int) * (25396004244882213731232465343880040025000000 : Int) = (3791532211854006224549846221579835605185601 : Int) * 5039444834987502245000 * 5039444834987502245000 := rfl
  have hBridge6 : (q11EdgeS002G035082E2U * q11EdgeS002G035082E2U) = N3.frac (3791532211854006224549846221579835605185601) (25396004244882213731232465343880040025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082E2U ^ 2) = (q11EdgeS002G035082E2U * q11EdgeS002G035082E2U) := pow_two q11EdgeS002G035082E2U
  have hBridge8 : (q11EdgeS002G035082E2U ^ 2) = N3.frac (3791532211854006224549846221579835605185601) (25396004244882213731232465343880040025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082Y = N3.frac (203397472530000000) (1007888966997500449) := rfl
  have hInt10 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1015840169795288549249298613755201601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (203397472530000000 : Int) * (203397472530000000 : Int) * (1015840169795288549249298613755201601 : Int) = (41370531831592104600900000000000000 : Int) * 1007888966997500449 * 1007888966997500449 := rfl
  have hBridge14 : (q11EdgeS002G035082Y * q11EdgeS002G035082Y) = N3.frac (41370531831592104600900000000000000) (1015840169795288549249298613755201601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G035082Y ^ 2) = (q11EdgeS002G035082Y * q11EdgeS002G035082Y) := pow_two q11EdgeS002G035082Y
  have hBridge16 : (q11EdgeS002G035082Y ^ 2) = N3.frac (41370531831592104600900000000000000) (1015840169795288549249298613755201601) := hBridge15.trans hBridge14
  have hInt17 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1015840169795288549249298613755201601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3791532211854006224549846221579835605185601 : Int) * 1015840169795288549249298613755201601 + (41370531831592104600900000000000000 : Int) * 25396004244882213731232465343880040025000000) * (25396004244882213731232465343880040025000000 : Int) = (4825795507643808839572346221579835605185601 : Int) * 25396004244882213731232465343880040025000000 * 1015840169795288549249298613755201601 := rfl
  have hBridge21 : ((q11EdgeS002G035082E2U ^ 2) + (q11EdgeS002G035082Y ^ 2)) = N3.frac (4825795507643808839572346221579835605185601) (25396004244882213731232465343880040025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G035082E2LogArgument = N3.frac (4825795507643808839572346221579835605185601) (25396004244882213731232465343880040025000000) := rfl
  have hInt23 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4825795507643808839572346221579835605185601 : Int) * 25396004244882213731232465343880040025000000 = (4825795507643808839572346221579835605185601 : Int) * 25396004244882213731232465343880040025000000 := rfl
  have hBridge26 : ((q11EdgeS002G035082E2U ^ 2) + (q11EdgeS002G035082Y ^ 2)) = q11EdgeS002G035082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G035082E2AtanArgument_exact : q11EdgeS002G035082E2U / q11EdgeS002G035082Y = q11EdgeS002G035082E2AtanArgument := by
  have hBridge1 : q11EdgeS002G035082E2U = N3.frac (1947185715809872672801) (5039444834987502245000) := rfl
  have hBridge2 : q11EdgeS002G035082Y = N3.frac (203397472530000000) (1007888966997500449) := rfl
  have hInt3 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1016987362650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (203397472530000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1947185715809872672801 : Int) * 1007888966997500449 * (1016987362650000000000 : Int) = (1947185715809872672801 : Int) * 5039444834987502245000 * (203397472530000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G035082E2U / q11EdgeS002G035082Y) = N3.frac (1947185715809872672801) (1016987362650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G035082E2AtanArgument = N3.frac (1947185715809872672801) (1016987362650000000000) := rfl
  have hInt10 : (1016987362650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1016987362650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1947185715809872672801 : Int) * 1016987362650000000000 = (1947185715809872672801 : Int) * 1016987362650000000000 := rfl
  have hBridge13 : (q11EdgeS002G035082E2U / q11EdgeS002G035082Y) = q11EdgeS002G035082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G035082E2LogK : Int := -2
def q11EdgeS002G035082E2LogDown : Rat := ((835724899517 : Rat) / 1099511627776)
def q11EdgeS002G035082E2LogUp : Rat := ((417862449759 : Rat) / 549755813888)
def q11EdgeS002G035082E2LogY : Rat := ((-263786728259 : Rat) / 1935236527293)
theorem q11EdgeS002G035082E2LogK_exact : logRed q11EdgeS002G035082E2LogArgument = q11EdgeS002G035082E2LogK := by
  have hBridge1 : q11EdgeS002G035082E2LogArgument = N3.frac (4825795507643808839572346221579835605185601) (25396004244882213731232465343880040025000000) := rfl
  have hInt2 : (25396004244882213731232465343880040025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (4332073762294486456230212185306970151174401 : Int) * 4825795507643808839572346221579835605185601 + (-823188636262543137370228129115974550648629 : Int) * 25396004244882213731232465343880040025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G035082E2LogArgument.num = (4825795507643808839572346221579835605185601 : Int) ∧ q11EdgeS002G035082E2LogArgument.den = (25396004244882213731232465343880040025000000 : Nat) := N3.canonical hInt2 (4332073762294486456230212185306970151174401) (-823188636262543137370228129115974550648629) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4825795507643808839572346221579835605185601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4825795507643808839572346221579835605185601 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4825795507643808839572346221579835605185601 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25396004244882213731232465343880040025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25396004244882213731232465343880040025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25396004244882213731232465343880040025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3174500530610276716404058167985005003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4825795507643808839572346221579835605185601 : Int) * 8 * (3174500530610276716404058167985005003125000 : Int) = (4825795507643808839572346221579835605185601 : Int) * 25396004244882213731232465343880040025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G035082E2LogArgument / pow2z (-3 : Int)) = N3.frac (4825795507643808839572346221579835605185601) (3174500530610276716404058167985005003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : 0 < (3174500530610276716404058167985005003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3174500530610276716404058167985005003124999 rfl
  have hInt42 : (4 : Int) * 3174500530610276716404058167985005003125000 < (4825795507643808839572346221579835605185601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1779384400490319653100805992799486803056802 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G035082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (141 : Int) - 144 = -3 := rfl
  have he : (Nat.log2 q11EdgeS002G035082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G035082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4825795507643808839572346221579835605185601 : Int) - (Nat.log2 25396004244882213731232465343880040025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS002G035082E2LogArgument (-3) he hBridge43
theorem q11EdgeS002G035082E2LogDown_exact : rdn (q11EdgeS002G035082E2LogArgument / pow2z q11EdgeS002G035082E2LogK) = q11EdgeS002G035082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS002G035082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G035082E2LogK]
  have hBridge9 : pow2z q11EdgeS002G035082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS002G035082E2LogArgument = N3.frac (4825795507643808839572346221579835605185601) (25396004244882213731232465343880040025000000) := rfl
  have hInt11 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6349001061220553432808116335970010006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4825795507643808839572346221579835605185601 : Int) * 4 * (6349001061220553432808116335970010006250000 : Int) = (4825795507643808839572346221579835605185601 : Int) * 25396004244882213731232465343880040025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS002G035082E2LogArgument / pow2z q11EdgeS002G035082E2LogK) = N3.frac (4825795507643808839572346221579835605185601) (6349001061220553432808116335970010006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (6349001061220553432808116335970010006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (835724899517 : Int) * 6349001061220553432808116335970010006250000 ≤ (4825795507643808839572346221579835605185601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1679124598075601784105399397336430125603376 rfl
  have hInt19 : (4825795507643808839572346221579835605185601 : Int) * 1099511627776 < ((835724899517 : Int)+1) * 6349001061220553432808116335970010006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4669876463144951648702716938633579880646623 rfl
  have hBridge20 : (rdn (q11EdgeS002G035082E2LogArgument / pow2z q11EdgeS002G035082E2LogK)) = N3.frac (835724899517) 1099511627776 := root129_rdn_cert (835724899517 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS002G035082E2LogDown = N3.frac (835724899517) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (835724899517 : Int) * 1099511627776 = (835724899517 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS002G035082E2LogArgument / pow2z q11EdgeS002G035082E2LogK)) = q11EdgeS002G035082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS002G035082E2LogUp_exact : rup (q11EdgeS002G035082E2LogArgument / pow2z q11EdgeS002G035082E2LogK) = q11EdgeS002G035082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS002G035082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G035082E2LogK]
  have hBridge16 : pow2z q11EdgeS002G035082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS002G035082E2LogArgument = N3.frac (4825795507643808839572346221579835605185601) (25396004244882213731232465343880040025000000) := rfl
  have hInt18 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6349001061220553432808116335970010006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4825795507643808839572346221579835605185601 : Int) * 4 * (6349001061220553432808116335970010006250000 : Int) = (4825795507643808839572346221579835605185601 : Int) * 25396004244882213731232465343880040025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G035082E2LogArgument / pow2z q11EdgeS002G035082E2LogK) = N3.frac (4825795507643808839572346221579835605185601) (6349001061220553432808116335970010006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (6349001061220553432808116335970010006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((835724899518 : Int)-1) * 6349001061220553432808116335970010006250000 < (4825795507643808839572346221579835605185601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1679124598075601784105399397336430125603375 rfl
  have hInt26 : (4825795507643808839572346221579835605185601 : Int) * 1099511627776 ≤ (835724899518 : Int) * 6349001061220553432808116335970010006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4669876463144951648702716938633579880646624 rfl
  have hBridge27 : (rup (q11EdgeS002G035082E2LogArgument / pow2z q11EdgeS002G035082E2LogK)) = N3.frac (835724899518) 1099511627776 := root129_rup_cert (835724899518 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS002G035082E2LogUp = N3.frac (417862449759) (549755813888) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (835724899518 : Int) * 549755813888 = (417862449759 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS002G035082E2LogArgument / pow2z q11EdgeS002G035082E2LogK)) = q11EdgeS002G035082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS002G035082E2LogY_exact : logCoordinate q11EdgeS002G035082E2LogDown = q11EdgeS002G035082E2LogY := by
  have hBridge1 : q11EdgeS002G035082E2LogDown = N3.frac (835724899517) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((835724899517 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-263786728259 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G035082E2LogDown - (1 : Rat)) = N3.frac (-263786728259) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((835724899517 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1935236527293 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G035082E2LogDown + (1 : Rat)) = N3.frac (1935236527293) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1935236527293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1935236527293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-263786728259 : Int) * 1099511627776 * (1935236527293 : Int) = (-263786728259 : Int) * 1099511627776 * (1935236527293 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G035082E2LogDown - (1 : Rat)) / (q11EdgeS002G035082E2LogDown + (1 : Rat))) = N3.frac (-263786728259) (1935236527293) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G035082E2LogDown = ((q11EdgeS002G035082E2LogDown - (1 : Rat)) / (q11EdgeS002G035082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G035082E2LogDown = N3.frac (-263786728259) (1935236527293) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G035082E2LogY = N3.frac (-263786728259) (1935236527293) := rfl
  have hInt23 : (1935236527293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1935236527293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-263786728259 : Int) * 1935236527293 = (-263786728259 : Int) * 1935236527293 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G035082E2LogDown = q11EdgeS002G035082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G035082E2LogH0 : Rat := ((95146230677358245336542521585101287579979305633030949867796646991979510932728812708211010290316651426668072783690589543461796 : Rat) / 94554020816614426215474070263625327860502123719370569977785702343715261922461704628459957919239911447419089028987761021161955)
def q11EdgeS002G035082E2LogH1 : Rat := ((8510787591384389735794150749580230566175050516487361176129628028658197243960484561797232916967011961 : Rat) / 25247123017949625921165177556514847260004098065350469556392887578990587217745653881750977194977878795)
def q11EdgeS002G035082E2LogH2 : Rat := ((1366415938328306904757578939187242958493475025283215046156981252370996336416 : Rat) / 6741302116805158227365426739319049355829874218345160147119647304001230067955)
def q11EdgeS002G035082E2LogH3 : Rat := ((52183437575525894838178798576849483493934801020365 : Rat) / 360002636322024841541643479642265208052998344374559)
def q11EdgeS002G035082E2LogH4 : Rat := ((1548992426826298565019484 : Rat) / 13732181527419924557662113)
def q11EdgeS002G035082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G035082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G035082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G035082E2LogP1 : Rat := ((69583438005587509171081 : Rat) / 3745140416569070333907849)
def q11EdgeS002G035082E2LogP2 : Rat := ((4841854844677440195991912571692914283726708561 : Rat) / 14026076739819149670453642063984358755311623806801)
def q11EdgeS002G035082E2LogP3 : Rat := ((336912906416666198226189264808142177693051532572759724199213576324441 : Rat) / 52529626884196038135315013553135449525947071831260988159373875096113481049)
def q11EdgeS002G035082E2LogP4 : Rat := ((23443558336926398525426427759297229528242997651362903335332114894810938234518658858630690721 : Rat) / 196730828711295786398689695245570238389642322587146516023840682433692887411005095182475146973853601)
def q11EdgeS002G035082E2LogP5 : Rat := ((1631283388167892259567649947488649774521667667160209028219384792037068517839202277535646673822094186273201188239401 : Rat) / 736784577791800723756940807249028528783133431579510934891836641639339703291909386715272399370700608681187706719385150814249)
def q11EdgeS002G035082E2LogP6 : Rat := ((113510306510125275526325661769295473138677920453740521842351910627347038169586843931897385496805402294578730212189572220541879727293962481 : Rat) / 2759361700592851169662303962449714331387240747450538247296985901495265837721897804125221128530246301123383457638921454973613662274190989356482140401)
theorem q11EdgeS002G035082E2LogH6_exact : hsum (q11EdgeS002G035082E2LogY ^ 2) 6 0 = q11EdgeS002G035082E2LogH6 := by
  have hBridge1 : q11EdgeS002G035082E2LogY = N3.frac (-263786728259) (1935236527293) := rfl
  have hInt2 : (1935236527293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1935236527293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3745140416569070333907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-263786728259 : Int) * (-263786728259 : Int) * (3745140416569070333907849 : Int) = (69583438005587509171081 : Int) * 1935236527293 * 1935236527293 := rfl
  have hBridge6 : (q11EdgeS002G035082E2LogY * q11EdgeS002G035082E2LogY) = N3.frac (69583438005587509171081) (3745140416569070333907849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082E2LogY ^ 2) = (q11EdgeS002G035082E2LogY * q11EdgeS002G035082E2LogY) := pow_two q11EdgeS002G035082E2LogY
  have hBridge8 : (q11EdgeS002G035082E2LogY ^ 2) = N3.frac (69583438005587509171081) (3745140416569070333907849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G035082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G035082E2LogH5_exact : hsum (q11EdgeS002G035082E2LogY ^ 2) 5 1 = q11EdgeS002G035082E2LogH5 := by
  have hBridge1 : q11EdgeS002G035082E2LogY = N3.frac (-263786728259) (1935236527293) := rfl
  have hInt2 : (1935236527293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1935236527293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3745140416569070333907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-263786728259 : Int) * (-263786728259 : Int) * (3745140416569070333907849 : Int) = (69583438005587509171081 : Int) * 1935236527293 * 1935236527293 := rfl
  have hBridge6 : (q11EdgeS002G035082E2LogY * q11EdgeS002G035082E2LogY) = N3.frac (69583438005587509171081) (3745140416569070333907849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082E2LogY ^ 2) = (q11EdgeS002G035082E2LogY * q11EdgeS002G035082E2LogY) := pow_two q11EdgeS002G035082E2LogY
  have hBridge8 : (q11EdgeS002G035082E2LogY ^ 2) = N3.frac (69583438005587509171081) (3745140416569070333907849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3745140416569070333907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (69583438005587509171081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3745140416569070333907849 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G035082E2LogY ^ 2) * q11EdgeS002G035082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G035082E2LogY ^ 2) * q11EdgeS002G035082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G035082E2LogY ^ 2) * q11EdgeS002G035082E2LogH6)) = q11EdgeS002G035082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082E2LogY ^ 2) 5 0 q11EdgeS002G035082E2LogH6 q11EdgeS002G035082E2LogH5 q11EdgeS002G035082E2LogH6_exact hBridge32
theorem q11EdgeS002G035082E2LogH4_exact : hsum (q11EdgeS002G035082E2LogY ^ 2) 4 2 = q11EdgeS002G035082E2LogH4 := by
  have hBridge1 : q11EdgeS002G035082E2LogY = N3.frac (-263786728259) (1935236527293) := rfl
  have hInt2 : (1935236527293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1935236527293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3745140416569070333907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-263786728259 : Int) * (-263786728259 : Int) * (3745140416569070333907849 : Int) = (69583438005587509171081 : Int) * 1935236527293 * 1935236527293 := rfl
  have hBridge6 : (q11EdgeS002G035082E2LogY * q11EdgeS002G035082E2LogY) = N3.frac (69583438005587509171081) (3745140416569070333907849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082E2LogY ^ 2) = (q11EdgeS002G035082E2LogY * q11EdgeS002G035082E2LogY) := pow_two q11EdgeS002G035082E2LogY
  have hBridge8 : (q11EdgeS002G035082E2LogY ^ 2) = N3.frac (69583438005587509171081) (3745140416569070333907849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082E2LogH4 = N3.frac (1548992426826298565019484) (13732181527419924557662113) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3745140416569070333907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41196544582259773672986339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (69583438005587509171081 : Int) * (1 : Int) * (41196544582259773672986339 : Int) = (69583438005587509171081 : Int) * 3745140416569070333907849 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G035082E2LogY ^ 2) * q11EdgeS002G035082E2LogH5) = N3.frac (69583438005587509171081) (41196544582259773672986339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41196544582259773672986339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13732181527419924557662113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 41196544582259773672986339 + (69583438005587509171081 : Int) * 9) * (13732181527419924557662113 : Int) = (1548992426826298565019484 : Int) * 9 * 41196544582259773672986339 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G035082E2LogY ^ 2) * q11EdgeS002G035082E2LogH5)) = N3.frac (1548992426826298565019484) (13732181527419924557662113) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13732181527419924557662113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13732181527419924557662113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1548992426826298565019484 : Int) * 13732181527419924557662113 = (1548992426826298565019484 : Int) * 13732181527419924557662113 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G035082E2LogY ^ 2) * q11EdgeS002G035082E2LogH5)) = q11EdgeS002G035082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082E2LogY ^ 2) 4 1 q11EdgeS002G035082E2LogH5 q11EdgeS002G035082E2LogH4 q11EdgeS002G035082E2LogH5_exact hBridge32
theorem q11EdgeS002G035082E2LogH3_exact : hsum (q11EdgeS002G035082E2LogY ^ 2) 3 3 = q11EdgeS002G035082E2LogH3 := by
  have hBridge1 : q11EdgeS002G035082E2LogY = N3.frac (-263786728259) (1935236527293) := rfl
  have hInt2 : (1935236527293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1935236527293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3745140416569070333907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-263786728259 : Int) * (-263786728259 : Int) * (3745140416569070333907849 : Int) = (69583438005587509171081 : Int) * 1935236527293 * 1935236527293 := rfl
  have hBridge6 : (q11EdgeS002G035082E2LogY * q11EdgeS002G035082E2LogY) = N3.frac (69583438005587509171081) (3745140416569070333907849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082E2LogY ^ 2) = (q11EdgeS002G035082E2LogY * q11EdgeS002G035082E2LogY) := pow_two q11EdgeS002G035082E2LogY
  have hBridge8 : (q11EdgeS002G035082E2LogY ^ 2) = N3.frac (69583438005587509171081) (3745140416569070333907849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082E2LogH3 = N3.frac (52183437575525894838178798576849483493934801020365) (360002636322024841541643479642265208052998344374559) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082E2LogH4 = N3.frac (1548992426826298565019484) (13732181527419924557662113) := rfl
  have hInt19 : (3745140416569070333907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13732181527419924557662113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51428948046003548791663354234609315436142620624937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (69583438005587509171081 : Int) * (1548992426826298565019484 : Int) * (51428948046003548791663354234609315436142620624937 : Int) = (107784218503192292359349191748595436827454342204 : Int) * 3745140416569070333907849 * 13732181527419924557662113 := rfl
  have hBridge23 : ((q11EdgeS002G035082E2LogY ^ 2) * q11EdgeS002G035082E2LogH4) = N3.frac (107784218503192292359349191748595436827454342204) (51428948046003548791663354234609315436142620624937) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51428948046003548791663354234609315436142620624937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (360002636322024841541643479642265208052998344374559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 51428948046003548791663354234609315436142620624937 + (107784218503192292359349191748595436827454342204 : Int) * 7) * (360002636322024841541643479642265208052998344374559 : Int) = (52183437575525894838178798576849483493934801020365 : Int) * 7 * 51428948046003548791663354234609315436142620624937 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G035082E2LogY ^ 2) * q11EdgeS002G035082E2LogH4)) = N3.frac (52183437575525894838178798576849483493934801020365) (360002636322024841541643479642265208052998344374559) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (360002636322024841541643479642265208052998344374559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (360002636322024841541643479642265208052998344374559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52183437575525894838178798576849483493934801020365 : Int) * 360002636322024841541643479642265208052998344374559 = (52183437575525894838178798576849483493934801020365 : Int) * 360002636322024841541643479642265208052998344374559 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G035082E2LogY ^ 2) * q11EdgeS002G035082E2LogH4)) = q11EdgeS002G035082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082E2LogY ^ 2) 3 2 q11EdgeS002G035082E2LogH4 q11EdgeS002G035082E2LogH3 q11EdgeS002G035082E2LogH4_exact hBridge32
theorem q11EdgeS002G035082E2LogH2_exact : hsum (q11EdgeS002G035082E2LogY ^ 2) 2 4 = q11EdgeS002G035082E2LogH2 := by
  have hBridge1 : q11EdgeS002G035082E2LogY = N3.frac (-263786728259) (1935236527293) := rfl
  have hInt2 : (1935236527293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1935236527293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3745140416569070333907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-263786728259 : Int) * (-263786728259 : Int) * (3745140416569070333907849 : Int) = (69583438005587509171081 : Int) * 1935236527293 * 1935236527293 := rfl
  have hBridge6 : (q11EdgeS002G035082E2LogY * q11EdgeS002G035082E2LogY) = N3.frac (69583438005587509171081) (3745140416569070333907849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082E2LogY ^ 2) = (q11EdgeS002G035082E2LogY * q11EdgeS002G035082E2LogY) := pow_two q11EdgeS002G035082E2LogY
  have hBridge8 : (q11EdgeS002G035082E2LogY ^ 2) = N3.frac (69583438005587509171081) (3745140416569070333907849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082E2LogH2 = N3.frac (1366415938328306904757578939187242958493475025283215046156981252370996336416) (6741302116805158227365426739319049355829874218345160147119647304001230067955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082E2LogH3 = N3.frac (52183437575525894838178798576849483493934801020365) (360002636322024841541643479642265208052998344374559) := rfl
  have hInt19 : (3745140416569070333907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (360002636322024841541643479642265208052998344374559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1348260423361031645473085347863809871165974843669032029423929460800246013591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (69583438005587509171081 : Int) * (52183437575525894838178798576849483493934801020365 : Int) * (1348260423361031645473085347863809871165974843669032029423929460800246013591 : Int) = (3631102993455051856898718264686617465500036322836603346610358314150064565 : Int) * 3745140416569070333907849 * 360002636322024841541643479642265208052998344374559 := rfl
  have hBridge23 : ((q11EdgeS002G035082E2LogY ^ 2) * q11EdgeS002G035082E2LogH3) = N3.frac (3631102993455051856898718264686617465500036322836603346610358314150064565) (1348260423361031645473085347863809871165974843669032029423929460800246013591) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1348260423361031645473085347863809871165974843669032029423929460800246013591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6741302116805158227365426739319049355829874218345160147119647304001230067955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1348260423361031645473085347863809871165974843669032029423929460800246013591 + (3631102993455051856898718264686617465500036322836603346610358314150064565 : Int) * 5) * (6741302116805158227365426739319049355829874218345160147119647304001230067955 : Int) = (1366415938328306904757578939187242958493475025283215046156981252370996336416 : Int) * 5 * 1348260423361031645473085347863809871165974843669032029423929460800246013591 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G035082E2LogY ^ 2) * q11EdgeS002G035082E2LogH3)) = N3.frac (1366415938328306904757578939187242958493475025283215046156981252370996336416) (6741302116805158227365426739319049355829874218345160147119647304001230067955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6741302116805158227365426739319049355829874218345160147119647304001230067955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6741302116805158227365426739319049355829874218345160147119647304001230067955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1366415938328306904757578939187242958493475025283215046156981252370996336416 : Int) * 6741302116805158227365426739319049355829874218345160147119647304001230067955 = (1366415938328306904757578939187242958493475025283215046156981252370996336416 : Int) * 6741302116805158227365426739319049355829874218345160147119647304001230067955 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G035082E2LogY ^ 2) * q11EdgeS002G035082E2LogH3)) = q11EdgeS002G035082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082E2LogY ^ 2) 2 3 q11EdgeS002G035082E2LogH3 q11EdgeS002G035082E2LogH2 q11EdgeS002G035082E2LogH3_exact hBridge32
theorem q11EdgeS002G035082E2LogH1_exact : hsum (q11EdgeS002G035082E2LogY ^ 2) 1 5 = q11EdgeS002G035082E2LogH1 := by
  have hBridge1 : q11EdgeS002G035082E2LogY = N3.frac (-263786728259) (1935236527293) := rfl
  have hInt2 : (1935236527293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1935236527293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3745140416569070333907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-263786728259 : Int) * (-263786728259 : Int) * (3745140416569070333907849 : Int) = (69583438005587509171081 : Int) * 1935236527293 * 1935236527293 := rfl
  have hBridge6 : (q11EdgeS002G035082E2LogY * q11EdgeS002G035082E2LogY) = N3.frac (69583438005587509171081) (3745140416569070333907849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082E2LogY ^ 2) = (q11EdgeS002G035082E2LogY * q11EdgeS002G035082E2LogY) := pow_two q11EdgeS002G035082E2LogY
  have hBridge8 : (q11EdgeS002G035082E2LogY ^ 2) = N3.frac (69583438005587509171081) (3745140416569070333907849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082E2LogH1 = N3.frac (8510787591384389735794150749580230566175050516487361176129628028658197243960484561797232916967011961) (25247123017949625921165177556514847260004098065350469556392887578990587217745653881750977194977878795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082E2LogH2 = N3.frac (1366415938328306904757578939187242958493475025283215046156981252370996336416) (6741302116805158227365426739319049355829874218345160147119647304001230067955) := rfl
  have hInt19 : (3745140416569070333907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6741302116805158227365426739319049355829874218345160147119647304001230067955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25247123017949625921165177556514847260004098065350469556392887578990587217745653881750977194977878795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (69583438005587509171081 : Int) * (1366415938328306904757578939187242958493475025283215046156981252370996336416 : Int) * (25247123017949625921165177556514847260004098065350469556392887578990587217745653881750977194977878795 : Int) = (95079918734514428739091564075281479507017828037204657331998835661334838045266601213573851974385696 : Int) * 3745140416569070333907849 * 6741302116805158227365426739319049355829874218345160147119647304001230067955 := rfl
  have hBridge23 : ((q11EdgeS002G035082E2LogY ^ 2) * q11EdgeS002G035082E2LogH2) = N3.frac (95079918734514428739091564075281479507017828037204657331998835661334838045266601213573851974385696) (25247123017949625921165177556514847260004098065350469556392887578990587217745653881750977194977878795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25247123017949625921165177556514847260004098065350469556392887578990587217745653881750977194977878795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25247123017949625921165177556514847260004098065350469556392887578990587217745653881750977194977878795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 25247123017949625921165177556514847260004098065350469556392887578990587217745653881750977194977878795 + (95079918734514428739091564075281479507017828037204657331998835661334838045266601213573851974385696 : Int) * 3) * (25247123017949625921165177556514847260004098065350469556392887578990587217745653881750977194977878795 : Int) = (8510787591384389735794150749580230566175050516487361176129628028658197243960484561797232916967011961 : Int) * 3 * 25247123017949625921165177556514847260004098065350469556392887578990587217745653881750977194977878795 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G035082E2LogY ^ 2) * q11EdgeS002G035082E2LogH2)) = N3.frac (8510787591384389735794150749580230566175050516487361176129628028658197243960484561797232916967011961) (25247123017949625921165177556514847260004098065350469556392887578990587217745653881750977194977878795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25247123017949625921165177556514847260004098065350469556392887578990587217745653881750977194977878795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25247123017949625921165177556514847260004098065350469556392887578990587217745653881750977194977878795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8510787591384389735794150749580230566175050516487361176129628028658197243960484561797232916967011961 : Int) * 25247123017949625921165177556514847260004098065350469556392887578990587217745653881750977194977878795 = (8510787591384389735794150749580230566175050516487361176129628028658197243960484561797232916967011961 : Int) * 25247123017949625921165177556514847260004098065350469556392887578990587217745653881750977194977878795 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G035082E2LogY ^ 2) * q11EdgeS002G035082E2LogH2)) = q11EdgeS002G035082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082E2LogY ^ 2) 1 4 q11EdgeS002G035082E2LogH2 q11EdgeS002G035082E2LogH1 q11EdgeS002G035082E2LogH2_exact hBridge32
theorem q11EdgeS002G035082E2LogH0_exact : hsum (q11EdgeS002G035082E2LogY ^ 2) 0 6 = q11EdgeS002G035082E2LogH0 := by
  have hBridge1 : q11EdgeS002G035082E2LogY = N3.frac (-263786728259) (1935236527293) := rfl
  have hInt2 : (1935236527293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1935236527293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3745140416569070333907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-263786728259 : Int) * (-263786728259 : Int) * (3745140416569070333907849 : Int) = (69583438005587509171081 : Int) * 1935236527293 * 1935236527293 := rfl
  have hBridge6 : (q11EdgeS002G035082E2LogY * q11EdgeS002G035082E2LogY) = N3.frac (69583438005587509171081) (3745140416569070333907849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082E2LogY ^ 2) = (q11EdgeS002G035082E2LogY * q11EdgeS002G035082E2LogY) := pow_two q11EdgeS002G035082E2LogY
  have hBridge8 : (q11EdgeS002G035082E2LogY ^ 2) = N3.frac (69583438005587509171081) (3745140416569070333907849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082E2LogH0 = N3.frac (95146230677358245336542521585101287579979305633030949867796646991979510932728812708211010290316651426668072783690589543461796) (94554020816614426215474070263625327860502123719370569977785702343715261922461704628459957919239911447419089028987761021161955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082E2LogH1 = N3.frac (8510787591384389735794150749580230566175050516487361176129628028658197243960484561797232916967011961) (25247123017949625921165177556514847260004098065350469556392887578990587217745653881750977194977878795) := rfl
  have hInt19 : (3745140416569070333907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25247123017949625921165177556514847260004098065350469556392887578990587217745653881750977194977878795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (94554020816614426215474070263625327860502123719370569977785702343715261922461704628459957919239911447419089028987761021161955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (69583438005587509171081 : Int) * (8510787591384389735794150749580230566175050516487361176129628028658197243960484561797232916967011961 : Int) * (94554020816614426215474070263625327860502123719370569977785702343715261922461704628459957919239911447419089028987761021161955 : Int) = (592209860743819121068451321475959719477181913660379890010944648264249010267108079751052371076739979248983754702828522299841 : Int) * 3745140416569070333907849 * 25247123017949625921165177556514847260004098065350469556392887578990587217745653881750977194977878795 := rfl
  have hBridge23 : ((q11EdgeS002G035082E2LogY ^ 2) * q11EdgeS002G035082E2LogH1) = N3.frac (592209860743819121068451321475959719477181913660379890010944648264249010267108079751052371076739979248983754702828522299841) (94554020816614426215474070263625327860502123719370569977785702343715261922461704628459957919239911447419089028987761021161955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (94554020816614426215474070263625327860502123719370569977785702343715261922461704628459957919239911447419089028987761021161955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (94554020816614426215474070263625327860502123719370569977785702343715261922461704628459957919239911447419089028987761021161955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 94554020816614426215474070263625327860502123719370569977785702343715261922461704628459957919239911447419089028987761021161955 + (592209860743819121068451321475959719477181913660379890010944648264249010267108079751052371076739979248983754702828522299841 : Int) * 1) * (94554020816614426215474070263625327860502123719370569977785702343715261922461704628459957919239911447419089028987761021161955 : Int) = (95146230677358245336542521585101287579979305633030949867796646991979510932728812708211010290316651426668072783690589543461796 : Int) * 1 * 94554020816614426215474070263625327860502123719370569977785702343715261922461704628459957919239911447419089028987761021161955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G035082E2LogY ^ 2) * q11EdgeS002G035082E2LogH1)) = N3.frac (95146230677358245336542521585101287579979305633030949867796646991979510932728812708211010290316651426668072783690589543461796) (94554020816614426215474070263625327860502123719370569977785702343715261922461704628459957919239911447419089028987761021161955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (94554020816614426215474070263625327860502123719370569977785702343715261922461704628459957919239911447419089028987761021161955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (94554020816614426215474070263625327860502123719370569977785702343715261922461704628459957919239911447419089028987761021161955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (95146230677358245336542521585101287579979305633030949867796646991979510932728812708211010290316651426668072783690589543461796 : Int) * 94554020816614426215474070263625327860502123719370569977785702343715261922461704628459957919239911447419089028987761021161955 = (95146230677358245336542521585101287579979305633030949867796646991979510932728812708211010290316651426668072783690589543461796 : Int) * 94554020816614426215474070263625327860502123719370569977785702343715261922461704628459957919239911447419089028987761021161955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G035082E2LogY ^ 2) * q11EdgeS002G035082E2LogH1)) = q11EdgeS002G035082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082E2LogY ^ 2) 0 5 q11EdgeS002G035082E2LogH1 q11EdgeS002G035082E2LogH0 q11EdgeS002G035082E2LogH1_exact hBridge32
theorem q11EdgeS002G035082E2LogP0_exact : (q11EdgeS002G035082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G035082E2LogP0 := by
  have hBridge1 : q11EdgeS002G035082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G035082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G035082E2LogP1_exact : (q11EdgeS002G035082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G035082E2LogP1 := by
  have hBridge1 : q11EdgeS002G035082E2LogP1 = N3.frac (69583438005587509171081) (3745140416569070333907849) := rfl
  have hBridge2 : q11EdgeS002G035082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G035082E2LogY = N3.frac (-263786728259) (1935236527293) := rfl
  have hInt4 : (1935236527293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1935236527293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3745140416569070333907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-263786728259 : Int) * (-263786728259 : Int) * (3745140416569070333907849 : Int) = (69583438005587509171081 : Int) * 1935236527293 * 1935236527293 := rfl
  have hBridge8 : (q11EdgeS002G035082E2LogY * q11EdgeS002G035082E2LogY) = N3.frac (69583438005587509171081) (3745140416569070333907849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082E2LogY ^ 2) = (q11EdgeS002G035082E2LogY * q11EdgeS002G035082E2LogY) := pow_two q11EdgeS002G035082E2LogY
  have hBridge10 : (q11EdgeS002G035082E2LogY ^ 2) = N3.frac (69583438005587509171081) (3745140416569070333907849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3745140416569070333907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3745140416569070333907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (69583438005587509171081 : Int) * (3745140416569070333907849 : Int) = (69583438005587509171081 : Int) * 1 * 3745140416569070333907849 := rfl
  have hBridge15 : (q11EdgeS002G035082E2LogP0 * (q11EdgeS002G035082E2LogY ^ 2)) = N3.frac (69583438005587509171081) (3745140416569070333907849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3745140416569070333907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3745140416569070333907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (69583438005587509171081 : Int) * 3745140416569070333907849 = (69583438005587509171081 : Int) * 3745140416569070333907849 := rfl
  have hBridge19 : (q11EdgeS002G035082E2LogP0 * (q11EdgeS002G035082E2LogY ^ 2)) = q11EdgeS002G035082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082E2LogY ^ 2) 0 q11EdgeS002G035082E2LogP0 q11EdgeS002G035082E2LogP1 q11EdgeS002G035082E2LogP0_exact hBridge19
theorem q11EdgeS002G035082E2LogP2_exact : (q11EdgeS002G035082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G035082E2LogP2 := by
  have hBridge1 : q11EdgeS002G035082E2LogP2 = N3.frac (4841854844677440195991912571692914283726708561) (14026076739819149670453642063984358755311623806801) := rfl
  have hBridge2 : q11EdgeS002G035082E2LogP1 = N3.frac (69583438005587509171081) (3745140416569070333907849) := rfl
  have hBridge3 : q11EdgeS002G035082E2LogY = N3.frac (-263786728259) (1935236527293) := rfl
  have hInt4 : (1935236527293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1935236527293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3745140416569070333907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-263786728259 : Int) * (-263786728259 : Int) * (3745140416569070333907849 : Int) = (69583438005587509171081 : Int) * 1935236527293 * 1935236527293 := rfl
  have hBridge8 : (q11EdgeS002G035082E2LogY * q11EdgeS002G035082E2LogY) = N3.frac (69583438005587509171081) (3745140416569070333907849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082E2LogY ^ 2) = (q11EdgeS002G035082E2LogY * q11EdgeS002G035082E2LogY) := pow_two q11EdgeS002G035082E2LogY
  have hBridge10 : (q11EdgeS002G035082E2LogY ^ 2) = N3.frac (69583438005587509171081) (3745140416569070333907849) := hBridge9.trans hBridge8
  have hInt11 : (3745140416569070333907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3745140416569070333907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14026076739819149670453642063984358755311623806801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69583438005587509171081 : Int) * (69583438005587509171081 : Int) * (14026076739819149670453642063984358755311623806801 : Int) = (4841854844677440195991912571692914283726708561 : Int) * 3745140416569070333907849 * 3745140416569070333907849 := rfl
  have hBridge15 : (q11EdgeS002G035082E2LogP1 * (q11EdgeS002G035082E2LogY ^ 2)) = N3.frac (4841854844677440195991912571692914283726708561) (14026076739819149670453642063984358755311623806801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14026076739819149670453642063984358755311623806801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14026076739819149670453642063984358755311623806801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4841854844677440195991912571692914283726708561 : Int) * 14026076739819149670453642063984358755311623806801 = (4841854844677440195991912571692914283726708561 : Int) * 14026076739819149670453642063984358755311623806801 := rfl
  have hBridge19 : (q11EdgeS002G035082E2LogP1 * (q11EdgeS002G035082E2LogY ^ 2)) = q11EdgeS002G035082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082E2LogY ^ 2) 1 q11EdgeS002G035082E2LogP1 q11EdgeS002G035082E2LogP2 q11EdgeS002G035082E2LogP1_exact hBridge19
theorem q11EdgeS002G035082E2LogP3_exact : (q11EdgeS002G035082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G035082E2LogP3 := by
  have hBridge1 : q11EdgeS002G035082E2LogP3 = N3.frac (336912906416666198226189264808142177693051532572759724199213576324441) (52529626884196038135315013553135449525947071831260988159373875096113481049) := rfl
  have hBridge2 : q11EdgeS002G035082E2LogP2 = N3.frac (4841854844677440195991912571692914283726708561) (14026076739819149670453642063984358755311623806801) := rfl
  have hBridge3 : q11EdgeS002G035082E2LogY = N3.frac (-263786728259) (1935236527293) := rfl
  have hInt4 : (1935236527293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1935236527293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3745140416569070333907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-263786728259 : Int) * (-263786728259 : Int) * (3745140416569070333907849 : Int) = (69583438005587509171081 : Int) * 1935236527293 * 1935236527293 := rfl
  have hBridge8 : (q11EdgeS002G035082E2LogY * q11EdgeS002G035082E2LogY) = N3.frac (69583438005587509171081) (3745140416569070333907849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082E2LogY ^ 2) = (q11EdgeS002G035082E2LogY * q11EdgeS002G035082E2LogY) := pow_two q11EdgeS002G035082E2LogY
  have hBridge10 : (q11EdgeS002G035082E2LogY ^ 2) = N3.frac (69583438005587509171081) (3745140416569070333907849) := hBridge9.trans hBridge8
  have hInt11 : (14026076739819149670453642063984358755311623806801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3745140416569070333907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52529626884196038135315013553135449525947071831260988159373875096113481049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4841854844677440195991912571692914283726708561 : Int) * (69583438005587509171081 : Int) * (52529626884196038135315013553135449525947071831260988159373875096113481049 : Int) = (336912906416666198226189264808142177693051532572759724199213576324441 : Int) * 14026076739819149670453642063984358755311623806801 * 3745140416569070333907849 := rfl
  have hBridge15 : (q11EdgeS002G035082E2LogP2 * (q11EdgeS002G035082E2LogY ^ 2)) = N3.frac (336912906416666198226189264808142177693051532572759724199213576324441) (52529626884196038135315013553135449525947071831260988159373875096113481049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (52529626884196038135315013553135449525947071831260988159373875096113481049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (52529626884196038135315013553135449525947071831260988159373875096113481049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (336912906416666198226189264808142177693051532572759724199213576324441 : Int) * 52529626884196038135315013553135449525947071831260988159373875096113481049 = (336912906416666198226189264808142177693051532572759724199213576324441 : Int) * 52529626884196038135315013553135449525947071831260988159373875096113481049 := rfl
  have hBridge19 : (q11EdgeS002G035082E2LogP2 * (q11EdgeS002G035082E2LogY ^ 2)) = q11EdgeS002G035082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082E2LogY ^ 2) 2 q11EdgeS002G035082E2LogP2 q11EdgeS002G035082E2LogP3 q11EdgeS002G035082E2LogP2_exact hBridge19
theorem q11EdgeS002G035082E2LogP4_exact : (q11EdgeS002G035082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G035082E2LogP4 := by
  have hBridge1 : q11EdgeS002G035082E2LogP4 = N3.frac (23443558336926398525426427759297229528242997651362903335332114894810938234518658858630690721) (196730828711295786398689695245570238389642322587146516023840682433692887411005095182475146973853601) := rfl
  have hBridge2 : q11EdgeS002G035082E2LogP3 = N3.frac (336912906416666198226189264808142177693051532572759724199213576324441) (52529626884196038135315013553135449525947071831260988159373875096113481049) := rfl
  have hBridge3 : q11EdgeS002G035082E2LogY = N3.frac (-263786728259) (1935236527293) := rfl
  have hInt4 : (1935236527293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1935236527293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3745140416569070333907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-263786728259 : Int) * (-263786728259 : Int) * (3745140416569070333907849 : Int) = (69583438005587509171081 : Int) * 1935236527293 * 1935236527293 := rfl
  have hBridge8 : (q11EdgeS002G035082E2LogY * q11EdgeS002G035082E2LogY) = N3.frac (69583438005587509171081) (3745140416569070333907849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082E2LogY ^ 2) = (q11EdgeS002G035082E2LogY * q11EdgeS002G035082E2LogY) := pow_two q11EdgeS002G035082E2LogY
  have hBridge10 : (q11EdgeS002G035082E2LogY ^ 2) = N3.frac (69583438005587509171081) (3745140416569070333907849) := hBridge9.trans hBridge8
  have hInt11 : (52529626884196038135315013553135449525947071831260988159373875096113481049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3745140416569070333907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (196730828711295786398689695245570238389642322587146516023840682433692887411005095182475146973853601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (336912906416666198226189264808142177693051532572759724199213576324441 : Int) * (69583438005587509171081 : Int) * (196730828711295786398689695245570238389642322587146516023840682433692887411005095182475146973853601 : Int) = (23443558336926398525426427759297229528242997651362903335332114894810938234518658858630690721 : Int) * 52529626884196038135315013553135449525947071831260988159373875096113481049 * 3745140416569070333907849 := rfl
  have hBridge15 : (q11EdgeS002G035082E2LogP3 * (q11EdgeS002G035082E2LogY ^ 2)) = N3.frac (23443558336926398525426427759297229528242997651362903335332114894810938234518658858630690721) (196730828711295786398689695245570238389642322587146516023840682433692887411005095182475146973853601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (196730828711295786398689695245570238389642322587146516023840682433692887411005095182475146973853601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (196730828711295786398689695245570238389642322587146516023840682433692887411005095182475146973853601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23443558336926398525426427759297229528242997651362903335332114894810938234518658858630690721 : Int) * 196730828711295786398689695245570238389642322587146516023840682433692887411005095182475146973853601 = (23443558336926398525426427759297229528242997651362903335332114894810938234518658858630690721 : Int) * 196730828711295786398689695245570238389642322587146516023840682433692887411005095182475146973853601 := rfl
  have hBridge19 : (q11EdgeS002G035082E2LogP3 * (q11EdgeS002G035082E2LogY ^ 2)) = q11EdgeS002G035082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082E2LogY ^ 2) 3 q11EdgeS002G035082E2LogP3 q11EdgeS002G035082E2LogP4 q11EdgeS002G035082E2LogP3_exact hBridge19
theorem q11EdgeS002G035082E2LogP5_exact : (q11EdgeS002G035082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G035082E2LogP5 := by
  have hBridge1 : q11EdgeS002G035082E2LogP5 = N3.frac (1631283388167892259567649947488649774521667667160209028219384792037068517839202277535646673822094186273201188239401) (736784577791800723756940807249028528783133431579510934891836641639339703291909386715272399370700608681187706719385150814249) := rfl
  have hBridge2 : q11EdgeS002G035082E2LogP4 = N3.frac (23443558336926398525426427759297229528242997651362903335332114894810938234518658858630690721) (196730828711295786398689695245570238389642322587146516023840682433692887411005095182475146973853601) := rfl
  have hBridge3 : q11EdgeS002G035082E2LogY = N3.frac (-263786728259) (1935236527293) := rfl
  have hInt4 : (1935236527293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1935236527293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3745140416569070333907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-263786728259 : Int) * (-263786728259 : Int) * (3745140416569070333907849 : Int) = (69583438005587509171081 : Int) * 1935236527293 * 1935236527293 := rfl
  have hBridge8 : (q11EdgeS002G035082E2LogY * q11EdgeS002G035082E2LogY) = N3.frac (69583438005587509171081) (3745140416569070333907849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082E2LogY ^ 2) = (q11EdgeS002G035082E2LogY * q11EdgeS002G035082E2LogY) := pow_two q11EdgeS002G035082E2LogY
  have hBridge10 : (q11EdgeS002G035082E2LogY ^ 2) = N3.frac (69583438005587509171081) (3745140416569070333907849) := hBridge9.trans hBridge8
  have hInt11 : (196730828711295786398689695245570238389642322587146516023840682433692887411005095182475146973853601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3745140416569070333907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (736784577791800723756940807249028528783133431579510934891836641639339703291909386715272399370700608681187706719385150814249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23443558336926398525426427759297229528242997651362903335332114894810938234518658858630690721 : Int) * (69583438005587509171081 : Int) * (736784577791800723756940807249028528783133431579510934891836641639339703291909386715272399370700608681187706719385150814249 : Int) = (1631283388167892259567649947488649774521667667160209028219384792037068517839202277535646673822094186273201188239401 : Int) * 196730828711295786398689695245570238389642322587146516023840682433692887411005095182475146973853601 * 3745140416569070333907849 := rfl
  have hBridge15 : (q11EdgeS002G035082E2LogP4 * (q11EdgeS002G035082E2LogY ^ 2)) = N3.frac (1631283388167892259567649947488649774521667667160209028219384792037068517839202277535646673822094186273201188239401) (736784577791800723756940807249028528783133431579510934891836641639339703291909386715272399370700608681187706719385150814249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (736784577791800723756940807249028528783133431579510934891836641639339703291909386715272399370700608681187706719385150814249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (736784577791800723756940807249028528783133431579510934891836641639339703291909386715272399370700608681187706719385150814249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1631283388167892259567649947488649774521667667160209028219384792037068517839202277535646673822094186273201188239401 : Int) * 736784577791800723756940807249028528783133431579510934891836641639339703291909386715272399370700608681187706719385150814249 = (1631283388167892259567649947488649774521667667160209028219384792037068517839202277535646673822094186273201188239401 : Int) * 736784577791800723756940807249028528783133431579510934891836641639339703291909386715272399370700608681187706719385150814249 := rfl
  have hBridge19 : (q11EdgeS002G035082E2LogP4 * (q11EdgeS002G035082E2LogY ^ 2)) = q11EdgeS002G035082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082E2LogY ^ 2) 4 q11EdgeS002G035082E2LogP4 q11EdgeS002G035082E2LogP5 q11EdgeS002G035082E2LogP4_exact hBridge19
theorem q11EdgeS002G035082E2LogP6_exact : (q11EdgeS002G035082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G035082E2LogP6 := by
  have hBridge1 : q11EdgeS002G035082E2LogP6 = N3.frac (113510306510125275526325661769295473138677920453740521842351910627347038169586843931897385496805402294578730212189572220541879727293962481) (2759361700592851169662303962449714331387240747450538247296985901495265837721897804125221128530246301123383457638921454973613662274190989356482140401) := rfl
  have hBridge2 : q11EdgeS002G035082E2LogP5 = N3.frac (1631283388167892259567649947488649774521667667160209028219384792037068517839202277535646673822094186273201188239401) (736784577791800723756940807249028528783133431579510934891836641639339703291909386715272399370700608681187706719385150814249) := rfl
  have hBridge3 : q11EdgeS002G035082E2LogY = N3.frac (-263786728259) (1935236527293) := rfl
  have hInt4 : (1935236527293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1935236527293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3745140416569070333907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-263786728259 : Int) * (-263786728259 : Int) * (3745140416569070333907849 : Int) = (69583438005587509171081 : Int) * 1935236527293 * 1935236527293 := rfl
  have hBridge8 : (q11EdgeS002G035082E2LogY * q11EdgeS002G035082E2LogY) = N3.frac (69583438005587509171081) (3745140416569070333907849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082E2LogY ^ 2) = (q11EdgeS002G035082E2LogY * q11EdgeS002G035082E2LogY) := pow_two q11EdgeS002G035082E2LogY
  have hBridge10 : (q11EdgeS002G035082E2LogY ^ 2) = N3.frac (69583438005587509171081) (3745140416569070333907849) := hBridge9.trans hBridge8
  have hInt11 : (736784577791800723756940807249028528783133431579510934891836641639339703291909386715272399370700608681187706719385150814249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3745140416569070333907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2759361700592851169662303962449714331387240747450538247296985901495265837721897804125221128530246301123383457638921454973613662274190989356482140401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1631283388167892259567649947488649774521667667160209028219384792037068517839202277535646673822094186273201188239401 : Int) * (69583438005587509171081 : Int) * (2759361700592851169662303962449714331387240747450538247296985901495265837721897804125221128530246301123383457638921454973613662274190989356482140401 : Int) = (113510306510125275526325661769295473138677920453740521842351910627347038169586843931897385496805402294578730212189572220541879727293962481 : Int) * 736784577791800723756940807249028528783133431579510934891836641639339703291909386715272399370700608681187706719385150814249 * 3745140416569070333907849 := rfl
  have hBridge15 : (q11EdgeS002G035082E2LogP5 * (q11EdgeS002G035082E2LogY ^ 2)) = N3.frac (113510306510125275526325661769295473138677920453740521842351910627347038169586843931897385496805402294578730212189572220541879727293962481) (2759361700592851169662303962449714331387240747450538247296985901495265837721897804125221128530246301123383457638921454973613662274190989356482140401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2759361700592851169662303962449714331387240747450538247296985901495265837721897804125221128530246301123383457638921454973613662274190989356482140401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2759361700592851169662303962449714331387240747450538247296985901495265837721897804125221128530246301123383457638921454973613662274190989356482140401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (113510306510125275526325661769295473138677920453740521842351910627347038169586843931897385496805402294578730212189572220541879727293962481 : Int) * 2759361700592851169662303962449714331387240747450538247296985901495265837721897804125221128530246301123383457638921454973613662274190989356482140401 = (113510306510125275526325661769295473138677920453740521842351910627347038169586843931897385496805402294578730212189572220541879727293962481 : Int) * 2759361700592851169662303962449714331387240747450538247296985901495265837721897804125221128530246301123383457638921454973613662274190989356482140401 := rfl
  have hBridge19 : (q11EdgeS002G035082E2LogP5 * (q11EdgeS002G035082E2LogY ^ 2)) = q11EdgeS002G035082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082E2LogY ^ 2) 5 q11EdgeS002G035082E2LogP5 q11EdgeS002G035082E2LogP6 q11EdgeS002G035082E2LogP5_exact hBridge19
def q11EdgeS002G035082E2LogPositive : QI := ⟨((-1825866881883 : Rat) / 1099511627776), ((-28529170029 : Rat) / 17179869184)⟩
theorem q11EdgeS002G035082E2LogPositive_exact : logPos q11EdgeS002G035082E2LogArgument q11EdgeS002G035082E2LogK = q11EdgeS002G035082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G035082E2LogArgument q11EdgeS002G035082E2LogK q11EdgeS002G035082E2LogDown q11EdgeS002G035082E2LogUp q11EdgeS002G035082E2LogY q11EdgeS002G035082E2LogH0 q11EdgeS002G035082E2LogP6 q11EdgeS002G035082E2LogPositive
    q11EdgeS002G035082E2LogDown_exact q11EdgeS002G035082E2LogUp_exact q11EdgeS002G035082E2LogY_exact q11EdgeS002G035082E2LogH0_exact q11EdgeS002G035082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082E2LogDown = N3.frac (835724899517) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G035082E2LogUp = N3.frac (417862449759) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G035082E2LogY = N3.frac (-263786728259) (1935236527293) := rfl
  have hBridge7 : q11EdgeS002G035082E2LogH0 = N3.frac (95146230677358245336542521585101287579979305633030949867796646991979510932728812708211010290316651426668072783690589543461796) (94554020816614426215474070263625327860502123719370569977785702343715261922461704628459957919239911447419089028987761021161955) := rfl
  have hBridge8 : q11EdgeS002G035082E2LogP6 = N3.frac (113510306510125275526325661769295473138677920453740521842351910627347038169586843931897385496805402294578730212189572220541879727293962481) (2759361700592851169662303962449714331387240747450538247296985901495265837721897804125221128530246301123383457638921454973613662274190989356482140401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (835724899517 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 835724899516 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G035082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1935236527293 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1935236527292 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-263786728259 : Int) * 1 < (0 : Int) * 1935236527293 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263786728258 rfl
  have hBridge16 : q11EdgeS002G035082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G035082E2LogY) = N3.frac (263786728259) (1935236527293) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-263786728259) (1935236527293))
  have hInt18 : (1935236527293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (94554020816614426215474070263625327860502123719370569977785702343715261922461704628459957919239911447419089028987761021161955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (182984394886734934186599820276666156505236691445926146719596046757398494546428704298961953778334760379628155020055870049592849277930737815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-263786728259 : Int) * (95146230677358245336542521585101287579979305633030949867796646991979510932728812708211010290316651426668072783690589543461796 : Int) * (182984394886734934186599820276666156505236691445926146719596046757398494546428704298961953778334760379628155020055870049592849277930737815 : Int) = (-25098312896556428966583596143967755289851012823863843147313126095144649002907454947200563629483611228949315581182623231036663651600093164 : Int) * 1935236527293 * 94554020816614426215474070263625327860502123719370569977785702343715261922461704628459957919239911447419089028987761021161955 := rfl
  have hBridge22 : (q11EdgeS002G035082E2LogY * q11EdgeS002G035082E2LogH0) = N3.frac (-25098312896556428966583596143967755289851012823863843147313126095144649002907454947200563629483611228949315581182623231036663651600093164) (182984394886734934186599820276666156505236691445926146719596046757398494546428704298961953778334760379628155020055870049592849277930737815) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (182984394886734934186599820276666156505236691445926146719596046757398494546428704298961953778334760379628155020055870049592849277930737815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (182984394886734934186599820276666156505236691445926146719596046757398494546428704298961953778334760379628155020055870049592849277930737815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-25098312896556428966583596143967755289851012823863843147313126095144649002907454947200563629483611228949315581182623231036663651600093164 : Int) * (182984394886734934186599820276666156505236691445926146719596046757398494546428704298961953778334760379628155020055870049592849277930737815 : Int) = (-50196625793112857933167192287935510579702025647727686294626252190289298005814909894401127258967222457898631162365246462073327303200186328 : Int) * 1 * 182984394886734934186599820276666156505236691445926146719596046757398494546428704298961953778334760379628155020055870049592849277930737815 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G035082E2LogY * q11EdgeS002G035082E2LogH0)) = N3.frac (-50196625793112857933167192287935510579702025647727686294626252190289298005814909894401127258967222457898631162365246462073327303200186328) (182984394886734934186599820276666156505236691445926146719596046757398494546428704298961953778334760379628155020055870049592849277930737815) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1935236527293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2759361700592851169662303962449714331387240747450538247296985901495265837721897804125221128530246301123383457638921454973613662274190989356482140401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5340017555000616116878870275820578635813737175305525280982693840035679235872783988756735266492584256899974967279549329637126966726525095023270422208606894464493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (263786728259 : Int) * (113510306510125275526325661769295473138677920453740521842351910627347038169586843931897385496805402294578730212189572220541879727293962481 : Int) * (5340017555000616116878870275820578635813737175305525280982693840035679235872783988756735266492584256899974967279549329637126966726525095023270422208606894464493 : Int) = (29942512377982214687310370541875490122711266425254069015325337486105447371729305558564858730318374367683214575364124096733536045352753506386888450579 : Int) * 1935236527293 * 2759361700592851169662303962449714331387240747450538247296985901495265837721897804125221128530246301123383457638921454973613662274190989356482140401 := rfl
  have hBridge32 : ((-q11EdgeS002G035082E2LogY) * q11EdgeS002G035082E2LogP6) = N3.frac (29942512377982214687310370541875490122711266425254069015325337486105447371729305558564858730318374367683214575364124096733536045352753506386888450579) (5340017555000616116878870275820578635813737175305525280982693840035679235872783988756735266492584256899974967279549329637126966726525095023270422208606894464493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1935236527293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1935236527293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3745140416569070333907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-263786728259 : Int) * (-263786728259 : Int) * (3745140416569070333907849 : Int) = (69583438005587509171081 : Int) * 1935236527293 * 1935236527293 := rfl
  have hBridge37 : (q11EdgeS002G035082E2LogY * q11EdgeS002G035082E2LogY) = N3.frac (69583438005587509171081) (3745140416569070333907849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G035082E2LogY ^ 2) = (q11EdgeS002G035082E2LogY * q11EdgeS002G035082E2LogY) := pow_two q11EdgeS002G035082E2LogY
  have hBridge39 : (q11EdgeS002G035082E2LogY ^ 2) = N3.frac (69583438005587509171081) (3745140416569070333907849) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3745140416569070333907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3745140416569070333907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3745140416569070333907849 - (69583438005587509171081 : Int) * 1) * (3745140416569070333907849 : Int) = (3675556978563482824736768 : Int) * 1 * 3745140416569070333907849 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G035082E2LogY ^ 2)) = N3.frac (3675556978563482824736768) (3745140416569070333907849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5340017555000616116878870275820578635813737175305525280982693840035679235872783988756735266492584256899974967279549329637126966726525095023270422208606894464493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3745140416569070333907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5240801840993413018437298683259289733486575831252744966713873201033236947448461733843689040073987007733594824311670748363357958702899014046583795848329325182976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3675556978563482824736768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (29942512377982214687310370541875490122711266425254069015325337486105447371729305558564858730318374367683214575364124096733536045352753506386888450579 : Int) * 3745140416569070333907849 * (5240801840993413018437298683259289733486575831252744966713873201033236947448461733843689040073987007733594824311670748363357958702899014046583795848329325182976 : Int) = (29942512377982214687310370541875490122711266425254069015325337486105447371729305558564858730318374367683214575364124096733536045352753506386888450579 : Int) * 5340017555000616116878870275820578635813737175305525280982693840035679235872783988756735266492584256899974967279549329637126966726525095023270422208606894464493 * (3675556978563482824736768 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G035082E2LogY) * q11EdgeS002G035082E2LogP6) / ((1 : Rat) - (q11EdgeS002G035082E2LogY ^ 2))) = N3.frac (29942512377982214687310370541875490122711266425254069015325337486105447371729305558564858730318374367683214575364124096733536045352753506386888450579) (5240801840993413018437298683259289733486575831252744966713873201033236947448461733843689040073987007733594824311670748363357958702899014046583795848329325182976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (5240801840993413018437298683259289733486575831252744966713873201033236947448461733843689040073987007733594824311670748363357958702899014046583795848329325182976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2620400920496706509218649341629644866743287915626372483356936600516618473724230866921844520036993503866797412155835374181678979351449507023291897924164662591488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (29942512377982214687310370541875490122711266425254069015325337486105447371729305558564858730318374367683214575364124096733536045352753506386888450579 : Int) * (2620400920496706509218649341629644866743287915626372483356936600516618473724230866921844520036993503866797412155835374181678979351449507023291897924164662591488 : Int) = (29942512377982214687310370541875490122711266425254069015325337486105447371729305558564858730318374367683214575364124096733536045352753506386888450579 : Int) * 1 * 5240801840993413018437298683259289733486575831252744966713873201033236947448461733843689040073987007733594824311670748363357958702899014046583795848329325182976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G035082E2LogY) * q11EdgeS002G035082E2LogP6) / ((1 : Rat) - (q11EdgeS002G035082E2LogY ^ 2)))) = N3.frac (29942512377982214687310370541875490122711266425254069015325337486105447371729305558564858730318374367683214575364124096733536045352753506386888450579) (2620400920496706509218649341629644866743287915626372483356936600516618473724230866921844520036993503866797412155835374181678979351449507023291897924164662591488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS002G035082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS002G035082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS002G035082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS002G035082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((417862449759 : Int) * 1099511627776 - (835724899517 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G035082E2LogUp - q11EdgeS002G035082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (835724899517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (835724899517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (835724899517 : Int) = (1 : Int) * 1099511627776 * (835724899517 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G035082E2LogUp - q11EdgeS002G035082E2LogDown) / q11EdgeS002G035082E2LogDown) = N3.frac (1) (835724899517) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (182984394886734934186599820276666156505236691445926146719596046757398494546428704298961953778334760379628155020055870049592849277930737815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2620400920496706509218649341629644866743287915626372483356936600516618473724230866921844520036993503866797412155835374181678979351449507023291897924164662591488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1008854354391232006049179996527413273696165847516153406092420591198898112383828883764910140214242498988717003679996619059946407050308060203967380700803395097722880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-50196625793112857933167192287935510579702025647727686294626252190289298005814909894401127258967222457898631162365246462073327303200186328 : Int) * 2620400920496706509218649341629644866743287915626372483356936600516618473724230866921844520036993503866797412155835374181678979351449507023291897924164662591488 - (29942512377982214687310370541875490122711266425254069015325337486105447371729305558564858730318374367683214575364124096733536045352753506386888450579 : Int) * 182984394886734934186599820276666156505236691445926146719596046757398494546428704298961953778334760379628155020055870049592849277930737815) * (1008854354391232006049179996527413273696165847516153406092420591198898112383828883764910140214242498988717003679996619059946407050308060203967380700803395097722880 : Int) = (-276750837362851395983422760333346259678837944830999605503667436113969367495101702582870571324318344743400550953299343062507878972883369164510284935886689782234771 : Int) * 182984394886734934186599820276666156505236691445926146719596046757398494546428704298961953778334760379628155020055870049592849277930737815 * 2620400920496706509218649341629644866743287915626372483356936600516618473724230866921844520036993503866797412155835374181678979351449507023291897924164662591488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G035082E2LogY * q11EdgeS002G035082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G035082E2LogY) * q11EdgeS002G035082E2LogP6) / ((1 : Rat) - (q11EdgeS002G035082E2LogY ^ 2))))) = N3.frac (-276750837362851395983422760333346259678837944830999605503667436113969367495101702582870571324318344743400550953299343062507878972883369164510284935886689782234771) (1008854354391232006049179996527413273696165847516153406092420591198898112383828883764910140214242498988717003679996619059946407050308060203967380700803395097722880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G035082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1008854354391232006049179996527413273696165847516153406092420591198898112383828883764910140214242498988717003679996619059946407050308060203967380700803395097722880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (96211848677752686123769759800664260263077339889159527405969676132097064245589149834147466679977655314323139541625654130930557923346334476849306173401202688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-276750837362851395983422760333346259678837944830999605503667436113969367495101702582870571324318344743400550953299343062507878972883369164510284935886689782234771 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 1008854354391232006049179996527413273696165847516153406092420591198898112383828883764910140214242498988717003679996619059946407050308060203967380700803395097722880) * (96211848677752686123769759800664260263077339889159527405969676132097064245589149834147466679977655314323139541625654130930557923346334476849306173401202688000000000000000000000 : Int) = (-159770959858576210658595746750925516906204814432638444259618109883882290591656953963289210167765449831983966694300011665081709671251373640096183905758195708316837872058437803043 : Int) * 1008854354391232006049179996527413273696165847516153406092420591198898112383828883764910140214242498988717003679996619059946407050308060203967380700803395097722880 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G035082E2LogY * q11EdgeS002G035082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G035082E2LogY) * q11EdgeS002G035082E2LogP6) / ((1 : Rat) - (q11EdgeS002G035082E2LogY ^ 2))))) + ((q11EdgeS002G035082E2LogK : Rat) * L2.hi)) = N3.frac (-159770959858576210658595746750925516906204814432638444259618109883882290591656953963289210167765449831983966694300011665081709671251373640096183905758195708316837872058437803043) (96211848677752686123769759800664260263077339889159527405969676132097064245589149834147466679977655314323139541625654130930557923346334476849306173401202688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (182984394886734934186599820276666156505236691445926146719596046757398494546428704298961953778334760379628155020055870049592849277930737815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2620400920496706509218649341629644866743287915626372483356936600516618473724230866921844520036993503866797412155835374181678979351449507023291897924164662591488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1008854354391232006049179996527413273696165847516153406092420591198898112383828883764910140214242498988717003679996619059946407050308060203967380700803395097722880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-50196625793112857933167192287935510579702025647727686294626252190289298005814909894401127258967222457898631162365246462073327303200186328 : Int) * 2620400920496706509218649341629644866743287915626372483356936600516618473724230866921844520036993503866797412155835374181678979351449507023291897924164662591488 + (29942512377982214687310370541875490122711266425254069015325337486105447371729305558564858730318374367683214575364124096733536045352753506386888450579 : Int) * 182984394886734934186599820276666156505236691445926146719596046757398494546428704298961953778334760379628155020055870049592849277930737815) * (1008854354391232006049179996527413273696165847516153406092420591198898112383828883764910140214242498988717003679996619059946407050308060203967380700803395097722880 : Int) = (-276750837339795661452376455024117274361593817436511930356221802972168857630800508106639006044223403521055402690183267839477503418398546409588664735968785675288941 : Int) * 182984394886734934186599820276666156505236691445926146719596046757398494546428704298961953778334760379628155020055870049592849277930737815 * 2620400920496706509218649341629644866743287915626372483356936600516618473724230866921844520036993503866797412155835374181678979351449507023291897924164662591488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G035082E2LogY * q11EdgeS002G035082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G035082E2LogY) * q11EdgeS002G035082E2LogP6) / ((1 : Rat) - (q11EdgeS002G035082E2LogY ^ 2))))) = N3.frac (-276750837339795661452376455024117274361593817436511930356221802972168857630800508106639006044223403521055402690183267839477503418398546409588664735968785675288941) (1008854354391232006049179996527413273696165847516153406092420591198898112383828883764910140214242498988717003679996619059946407050308060203967380700803395097722880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1008854354391232006049179996527413273696165847516153406092420591198898112383828883764910140214242498988717003679996619059946407050308060203967380700803395097722880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (835724899517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1008854354391232006049179996527413273696165847516153406092420591198898112383828883764910140214242498988717003679996619059946407050308060203967380700803395097722880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-276750837339795661452376455024117274361593817436511930356221802972168857630800508106639006044223403521055402690183267839477503418398546409588664735968785675288941 : Int) * 835724899517 + (1 : Int) * 1008854354391232006049179996527413273696165847516153406092420591198898112383828883764910140214242498988717003679996619059946407050308060203967380700803395097722880) * (1008854354391232006049179996527413273696165847516153406092420591198898112383828883764910140214242498988717003679996619059946407050308060203967380700803395097722880 : Int) = (-276750837338588500633099333232293158768079179898054316159742577496187602918756097154779991943395710160579941934977380652863295644770395852254900025361053709992301 : Int) * 1008854354391232006049179996527413273696165847516153406092420591198898112383828883764910140214242498988717003679996619059946407050308060203967380700803395097722880 * 835724899517 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G035082E2LogY * q11EdgeS002G035082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G035082E2LogY) * q11EdgeS002G035082E2LogP6) / ((1 : Rat) - (q11EdgeS002G035082E2LogY ^ 2))))) + ((q11EdgeS002G035082E2LogUp - q11EdgeS002G035082E2LogDown) / q11EdgeS002G035082E2LogDown)) = N3.frac (-276750837338588500633099333232293158768079179898054316159742577496187602918756097154779991943395710160579941934977380652863295644770395852254900025361053709992301) (1008854354391232006049179996527413273696165847516153406092420591198898112383828883764910140214242498988717003679996619059946407050308060203967380700803395097722880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G035082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1008854354391232006049179996527413273696165847516153406092420591198898112383828883764910140214242498988717003679996619059946407050308060203967380700803395097722880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (96211848677752686123769759800664260263077339889159527405969676132097064245589149834147466679977655314323139541625654130930557923346334476849306173401202688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-276750837338588500633099333232293158768079179898054316159742577496187602918756097154779991943395710160579941934977380652863295644770395852254900025361053709992301 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 1008854354391232006049179996527413273696165847516153406092420591198898112383828883764910140214242498988717003679996619059946407050308060203967380700803395097722880) * (96211848677752686123769759800664260263077339889159527405969676132097064245589149834147466679977655314323139541625654130930557923346334476849306173401202688000000000000000000000 : Int) = (-159770959856262320644677715458025854418902308469694402445642089994736051178535687921486958771043582046496750765387806216204182688421996794700592386914902309206958877936733053917 : Int) * 1008854354391232006049179996527413273696165847516153406092420591198898112383828883764910140214242498988717003679996619059946407050308060203967380700803395097722880 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G035082E2LogY * q11EdgeS002G035082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G035082E2LogY) * q11EdgeS002G035082E2LogP6) / ((1 : Rat) - (q11EdgeS002G035082E2LogY ^ 2))))) + ((q11EdgeS002G035082E2LogUp - q11EdgeS002G035082E2LogDown) / q11EdgeS002G035082E2LogDown)) + ((q11EdgeS002G035082E2LogK : Rat) * L2.lo)) = N3.frac (-159770959856262320644677715458025854418902308469694402445642089994736051178535687921486958771043582046496750765387806216204182688421996794700592386914902309206958877936733053917) (96211848677752686123769759800664260263077339889159527405969676132097064245589149834147466679977655314323139541625654130930557923346334476849306173401202688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (96211848677752686123769759800664260263077339889159527405969676132097064245589149834147466679977655314323139541625654130930557923346334476849306173401202688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1825866881883 : Int) * 96211848677752686123769759800664260263077339889159527405969676132097064245589149834147466679977655314323139541625654130930557923346334476849306173401202688000000000000000000000 ≤ (-159770959858576210658595746750925516906204814432638444259618109883882290591656953963289210167765449831983966694300011665081709671251373640096183905758195708316837872058437803043 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10249349652602620186354190628340826215569387930784896807583033179999166805707565957279947538978135959959386112617280019251798444289165473989321996414391647943023380537783877632 rfl
  have hInt115 : (-159770959858576210658595746750925516906204814432638444259618109883882290591656953963289210167765449831983966694300011665081709671251373640096183905758195708316837872058437803043 : Int) * 1099511627776 < ((-1825866881883 : Int)+1) * 96211848677752686123769759800664260263077339889159527405969676132097064245589149834147466679977655314323139541625654130930557923346334476849306173401202688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85962499025150065937415569172323434047507951958374630598386642952097897439881583876867519140999519354363753429008374111678759479057169002859984176986811040056976619462216122367 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G035082E2LogY * q11EdgeS002G035082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G035082E2LogY) * q11EdgeS002G035082E2LogP6) / ((1 : Rat) - (q11EdgeS002G035082E2LogY ^ 2))))) + ((q11EdgeS002G035082E2LogK : Rat) * L2.hi))) = N3.frac (-1825866881883) 1099511627776 := root129_rdn_cert (-1825866881883 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (96211848677752686123769759800664260263077339889159527405969676132097064245589149834147466679977655314323139541625654130930557923346334476849306173401202688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1825866881856 : Int)-1) * 96211848677752686123769759800664260263077339889159527405969676132097064245589149834147466679977655314323139541625654130930557923346334476849306173401202688000000000000000000000 < (-159770959856262320644677715458025854418902308469694402445642089994736051178535687921486958771043582046496750765387806216204182688421996794700592386914902309206958877936733053917 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52890259728678663261754168266053322016108302898018599197304225775445654924335564180676213015664273024212672119816717571147429789915190613677063404042204069088147544135757201407 rfl
  have hInt119 : (-159770959856262320644677715458025854418902308469694402445642089994736051178535687921486958771043582046496750765387806216204182688421996794700592386914902309206958877936733053917 : Int) * 1099511627776 ≤ (-1825866881856 : Int) * 96211848677752686123769759800664260263077339889159527405969676132097064245589149834147466679977655314323139541625654130930557923346334476849306173401202688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43321588949074022862015591534610938246969036991140928208665450356651409321253585653471253664313382290110467421808936559783128133431143863172242769358998618911852455864242798592 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G035082E2LogY * q11EdgeS002G035082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G035082E2LogY) * q11EdgeS002G035082E2LogP6) / ((1 : Rat) - (q11EdgeS002G035082E2LogY ^ 2))))) + ((q11EdgeS002G035082E2LogUp - q11EdgeS002G035082E2LogDown) / q11EdgeS002G035082E2LogDown)) + ((q11EdgeS002G035082E2LogK : Rat) * L2.lo))) = N3.frac (-1825866881856) 1099511627776 := root129_rup_cert (-1825866881856 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G035082E2LogPositive.lo = N3.frac (-1825866881883) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G035082E2LogPositive.hi = N3.frac (-28529170029) (17179869184) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1825866881883 : Int) * 1099511627776 = (-1825866881883 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G035082E2LogY * q11EdgeS002G035082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G035082E2LogY) * q11EdgeS002G035082E2LogP6) / ((1 : Rat) - (q11EdgeS002G035082E2LogY ^ 2))))) + ((q11EdgeS002G035082E2LogK : Rat) * L2.hi))) = q11EdgeS002G035082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1825866881856 : Int) * 17179869184 = (-28529170029 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G035082E2LogY * q11EdgeS002G035082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G035082E2LogY) * q11EdgeS002G035082E2LogP6) / ((1 : Rat) - (q11EdgeS002G035082E2LogY ^ 2))))) + ((q11EdgeS002G035082E2LogUp - q11EdgeS002G035082E2LogDown) / q11EdgeS002G035082E2LogDown)) + ((q11EdgeS002G035082E2LogK : Rat) * L2.lo))) = q11EdgeS002G035082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G035082E2LogValue : QI := ⟨((-1825866881883 : Rat) / 1099511627776), ((-28529170029 : Rat) / 17179869184)⟩
theorem q11EdgeS002G035082E2LogValue_exact : logI q11EdgeS002G035082E2LogArgument = q11EdgeS002G035082E2LogValue := by
  refine q11LogI082_exact q11EdgeS002G035082E2LogArgument q11EdgeS002G035082E2LogK q11EdgeS002G035082E2LogPositive q11EdgeS002G035082E2LogValue q11EdgeS002G035082E2LogK_exact q11EdgeS002G035082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082E2LogArgument = N3.frac (4825795507643808839572346221579835605185601) (25396004244882213731232465343880040025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25396004244882213731232465343880040025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25396004244882213731232465343880040024999999 rfl
  have hInt7 : (0 : Int) * 25396004244882213731232465343880040025000000 < (4825795507643808839572346221579835605185601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4825795507643808839572346221579835605185600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G035082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G035082E2LogPositive.lo = N3.frac (-1825866881883) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G035082E2LogPositive.hi = N3.frac (-28529170029) (17179869184) := rfl
  have hBridge11 : q11EdgeS002G035082E2LogValue.lo = N3.frac (-1825866881883) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G035082E2LogValue.hi = N3.frac (-28529170029) (17179869184) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1825866881883 : Int) * 1099511627776 = (-1825866881883 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G035082E2LogPositive.lo = q11EdgeS002G035082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-28529170029 : Int) * 17179869184 = (-28529170029 : Int) * 17179869184 := rfl
  have hBridge20 : q11EdgeS002G035082E2LogPositive.hi = q11EdgeS002G035082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G035082E2AtanMagnitude : Rat := ((1947185715809872672801 : Rat) / 1016987362650000000000)
def q11EdgeS002G035082E2AtanReduced : Rat := ((1016987362650000000000 : Rat) / 1947185715809872672801)
def q11EdgeS002G035082E2AtanRatio : Rat := ((86789009490127327199 : Rat) / 4911358794269745345602)
def q11EdgeS002G035082E2AtanDown : Rat := ((19429556889 : Rat) / 1099511627776)
def q11EdgeS002G035082E2AtanUp : Rat := ((9714778445 : Rat) / 549755813888)
def q11EdgeS002G035082E2AtanIndex : Nat := 2
theorem q11EdgeS002G035082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G035082E2AtanArgument = q11EdgeS002G035082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS002G035082E2AtanArgument = N3.frac (1947185715809872672801) (1016987362650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1016987362650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1016987362649999999999 rfl
  have hInt5 : (0 : Int) * 1016987362650000000000 ≤ (1947185715809872672801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1947185715809872672801 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G035082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G035082E2AtanMagnitude = N3.frac (1947185715809872672801) (1016987362650000000000) := rfl
  have hInt8 : (1016987362650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1016987362650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1947185715809872672801 : Int) * 1016987362650000000000 = (1947185715809872672801 : Int) * 1016987362650000000000 := rfl
  have hBridge11 : q11EdgeS002G035082E2AtanArgument = q11EdgeS002G035082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G035082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS002G035082E2AtanMagnitude = q11EdgeS002G035082E2AtanReduced := by
  have hBridge1 : q11EdgeS002G035082E2AtanMagnitude = N3.frac (1947185715809872672801) (1016987362650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1016987362650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1016987362649999999999 rfl
  have hInt5 : (1 : Int) * 1016987362650000000000 < (1947185715809872672801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 930198353159872672800 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G035082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1016987362650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1947185715809872672801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1947185715809872672801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1016987362650000000000 * (1947185715809872672801 : Int) = (1016987362650000000000 : Int) * 1 * (1947185715809872672801 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G035082E2AtanMagnitude) = N3.frac (1016987362650000000000) (1947185715809872672801) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G035082E2AtanReduced = N3.frac (1016987362650000000000) (1947185715809872672801) := rfl
  have hInt14 : (1947185715809872672801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1947185715809872672801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1016987362650000000000 : Int) * 1947185715809872672801 = (1016987362650000000000 : Int) * 1947185715809872672801 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G035082E2AtanMagnitude) = q11EdgeS002G035082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G035082E2AtanIndex_exact : atIdx q11EdgeS002G035082E2AtanReduced = q11EdgeS002G035082E2AtanIndex := by
  have hBridge1 : q11EdgeS002G035082E2AtanReduced = N3.frac (1016987362650000000000) (1947185715809872672801) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1947185715809872672801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1947185715809872672800 rfl
  have hInt12 : (1 : Int) * 1947185715809872672801 ≤ (1016987362650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6188713185390127327199 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G035082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (1947185715809872672801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1947185715809872672800 rfl
  have hInt24 : (3 : Int) * 1947185715809872672801 ≤ (1016987362650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2294341753770381981597 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS002G035082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (1947185715809872672801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1947185715809872672800 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (1016987362650000000000 : Int) * 8 < (5 : Int) * 1947185715809872672801 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1600029677849363364004 rfl
  have hBridge37 : q11EdgeS002G035082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS002G035082E2AtanIndex]
theorem q11EdgeS002G035082E2AtanRatio_exact : (q11EdgeS002G035082E2AtanReduced - (q11EdgeS002G035082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS002G035082E2AtanReduced * ((q11EdgeS002G035082E2AtanIndex : Rat) / 4)) = q11EdgeS002G035082E2AtanRatio := by
  have hBridge1 : q11EdgeS002G035082E2AtanReduced = N3.frac (1016987362650000000000) (1947185715809872672801) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS002G035082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS002G035082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS002G035082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G035082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1947185715809872672801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3894371431619745345602 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1016987362650000000000 : Int) * 2 - (1 : Int) * 1947185715809872672801) * (3894371431619745345602 : Int) = (86789009490127327199 : Int) * 1947185715809872672801 * 2 := rfl
  have hBridge16 : (q11EdgeS002G035082E2AtanReduced - ((q11EdgeS002G035082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (86789009490127327199) (3894371431619745345602) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1947185715809872672801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1947185715809872672801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1016987362650000000000 : Int) * (1 : Int) * (1947185715809872672801 : Int) = (508493681325000000000 : Int) * 1947185715809872672801 * 2 := rfl
  have hBridge22 : (q11EdgeS002G035082E2AtanReduced * ((q11EdgeS002G035082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (508493681325000000000) (1947185715809872672801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1947185715809872672801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1947185715809872672801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1947185715809872672801 + (508493681325000000000 : Int) * 1) * (1947185715809872672801 : Int) = (2455679397134872672801 : Int) * 1 * 1947185715809872672801 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G035082E2AtanReduced * ((q11EdgeS002G035082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2455679397134872672801) (1947185715809872672801) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3894371431619745345602 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1947185715809872672801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4911358794269745345602 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2455679397134872672801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (86789009490127327199 : Int) * 1947185715809872672801 * (4911358794269745345602 : Int) = (86789009490127327199 : Int) * 3894371431619745345602 * (2455679397134872672801 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G035082E2AtanReduced - ((q11EdgeS002G035082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G035082E2AtanReduced * ((q11EdgeS002G035082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (86789009490127327199) (4911358794269745345602) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G035082E2AtanRatio = N3.frac (86789009490127327199) (4911358794269745345602) := rfl
  have hInt35 : (4911358794269745345602 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4911358794269745345602 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (86789009490127327199 : Int) * 4911358794269745345602 = (86789009490127327199 : Int) * 4911358794269745345602 := rfl
  have hBridge38 : ((q11EdgeS002G035082E2AtanReduced - ((q11EdgeS002G035082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G035082E2AtanReduced * ((q11EdgeS002G035082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G035082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G035082E2AtanDown_exact : rdn q11EdgeS002G035082E2AtanRatio = q11EdgeS002G035082E2AtanDown := by
  have hBridge1 : q11EdgeS002G035082E2AtanRatio = N3.frac (86789009490127327199) (4911358794269745345602) := rfl
  have hInt2 : 0 < (4911358794269745345602 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (19429556889 : Int) * 4911358794269745345602 ≤ (86789009490127327199 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2002144926155623727246 rfl
  have hInt4 : (86789009490127327199 : Int) * 1099511627776 < ((19429556889 : Int)+1) * 4911358794269745345602 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2909213868114121618355 rfl
  have hBridge5 : (rdn q11EdgeS002G035082E2AtanRatio) = N3.frac (19429556889) 1099511627776 := root129_rdn_cert (19429556889 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G035082E2AtanDown = N3.frac (19429556889) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19429556889 : Int) * 1099511627776 = (19429556889 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G035082E2AtanRatio) = q11EdgeS002G035082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G035082E2AtanUp_exact : rup q11EdgeS002G035082E2AtanRatio = q11EdgeS002G035082E2AtanUp := by
  have hBridge1 : q11EdgeS002G035082E2AtanRatio = N3.frac (86789009490127327199) (4911358794269745345602) := rfl
  have hInt2 : 0 < (4911358794269745345602 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((19429556890 : Int)-1) * 4911358794269745345602 < (86789009490127327199 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2002144926155623727245 rfl
  have hInt4 : (86789009490127327199 : Int) * 1099511627776 ≤ (19429556890 : Int) * 4911358794269745345602 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2909213868114121618356 rfl
  have hBridge5 : (rup q11EdgeS002G035082E2AtanRatio) = N3.frac (19429556890) 1099511627776 := root129_rup_cert (19429556890 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G035082E2AtanUp = N3.frac (9714778445) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19429556890 : Int) * 549755813888 = (9714778445 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G035082E2AtanRatio) = q11EdgeS002G035082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G035082E2AtanH0 : Rat := ((994062740670084287248712916541861406199870791428029151579659123289050337251844340464510847291900010389266851288586634347597 : Rat) / (385 * 2 ^ 400))
def q11EdgeS002G035082E2AtanH1 : Rat := ((822200966571605769003385777560831402399693828407891673948934121118033654437539226801313264081709609 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS002G035082E2AtanH2 : Rat := ((136016886310930095684948653302209701946317018179852346825597510358245700077 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G035082E2AtanH3 : Rat := ((16072614434195824056474319485751796737967717527335 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G035082E2AtanH4 : Rat := ((13294786446632794935543047 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G035082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G035082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G035082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G035082E2AtanP1 : Rat := ((377507680902887358321 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G035082E2AtanP2 : Rat := ((142512049140676224697384392375873847939041 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G035082E2AtanP3 : Rat := ((53799393171815002794205978658618635978688620794509978732110161 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G035082E2AtanP4 : Rat := ((20309684150274515074207109591320502948903953996313714090986271260645316203251999681 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G035082E2AtanP5 : Rat := ((7667061763440260619564194283645301667218201033556100224754936463051556918758042851430985581438824695601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G035082E2AtanP6 : Rat := ((2894374705655534746763566322782281922330990522429144121572093841197697925517116686987915769263062619033780355358203839445921 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G035082E2AtanH6_exact : hsum (-q11EdgeS002G035082E2AtanDown ^ 2) 6 0 = q11EdgeS002G035082E2AtanH6 := by
  have hBridge1 : q11EdgeS002G035082E2AtanDown = N3.frac (19429556889) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19429556889 : Int) * (19429556889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (377507680902887358321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G035082E2AtanDown * q11EdgeS002G035082E2AtanDown) = N3.frac (377507680902887358321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082E2AtanDown ^ 2) = (q11EdgeS002G035082E2AtanDown * q11EdgeS002G035082E2AtanDown) := pow_two q11EdgeS002G035082E2AtanDown
  have hBridge8 : (q11EdgeS002G035082E2AtanDown ^ 2) = N3.frac (377507680902887358321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082E2AtanDown ^ 2)) = N3.frac (-377507680902887358321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (377507680902887358321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G035082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G035082E2AtanH5_exact : hsum (-q11EdgeS002G035082E2AtanDown ^ 2) 5 1 = q11EdgeS002G035082E2AtanH5 := by
  have hBridge1 : q11EdgeS002G035082E2AtanDown = N3.frac (19429556889) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19429556889 : Int) * (19429556889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (377507680902887358321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G035082E2AtanDown * q11EdgeS002G035082E2AtanDown) = N3.frac (377507680902887358321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082E2AtanDown ^ 2) = (q11EdgeS002G035082E2AtanDown * q11EdgeS002G035082E2AtanDown) := pow_two q11EdgeS002G035082E2AtanDown
  have hBridge8 : (q11EdgeS002G035082E2AtanDown ^ 2) = N3.frac (377507680902887358321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082E2AtanDown ^ 2)) = N3.frac (-377507680902887358321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (377507680902887358321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-377507680902887358321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G035082E2AtanDown ^ 2)) * q11EdgeS002G035082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G035082E2AtanDown ^ 2)) * q11EdgeS002G035082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G035082E2AtanDown ^ 2)) * q11EdgeS002G035082E2AtanH6)) = q11EdgeS002G035082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082E2AtanDown ^ 2) 5 0 q11EdgeS002G035082E2AtanH6 q11EdgeS002G035082E2AtanH5 q11EdgeS002G035082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9ea9e1f0d51199b3 : q11EdgeS002G035082E2AtanH4 = N3.frac (13294786446632794935543047) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G035082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082E2AtanH4_exact : hsum (-q11EdgeS002G035082E2AtanDown ^ 2) 4 2 = q11EdgeS002G035082E2AtanH4 := by
  have hBridge1 : q11EdgeS002G035082E2AtanDown = N3.frac (19429556889) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19429556889 : Int) * (19429556889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (377507680902887358321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G035082E2AtanDown * q11EdgeS002G035082E2AtanDown) = N3.frac (377507680902887358321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082E2AtanDown ^ 2) = (q11EdgeS002G035082E2AtanDown * q11EdgeS002G035082E2AtanDown) := pow_two q11EdgeS002G035082E2AtanDown
  have hBridge8 : (q11EdgeS002G035082E2AtanDown ^ 2) = N3.frac (377507680902887358321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082E2AtanDown ^ 2)) = N3.frac (-377507680902887358321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (377507680902887358321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082E2AtanH4 = N3.frac (13294786446632794935543047) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9ea9e1f0d51199b3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-377507680902887358321 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-377507680902887358321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G035082E2AtanDown ^ 2)) * q11EdgeS002G035082E2AtanH5) = N3.frac (-377507680902887358321) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-377507680902887358321 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13294786446632794935543047 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G035082E2AtanDown ^ 2)) * q11EdgeS002G035082E2AtanH5)) = N3.frac (13294786446632794935543047) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13294786446632794935543047 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13294786446632794935543047 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G035082E2AtanDown ^ 2)) * q11EdgeS002G035082E2AtanH5)) = q11EdgeS002G035082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082E2AtanDown ^ 2) 4 1 q11EdgeS002G035082E2AtanH5 q11EdgeS002G035082E2AtanH4 q11EdgeS002G035082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1cacd6d642ae6ca4 : q11EdgeS002G035082E2AtanH3 = N3.frac (16072614434195824056474319485751796737967717527335) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G035082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082E2AtanH3_exact : hsum (-q11EdgeS002G035082E2AtanDown ^ 2) 3 3 = q11EdgeS002G035082E2AtanH3 := by
  have hBridge1 : q11EdgeS002G035082E2AtanDown = N3.frac (19429556889) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19429556889 : Int) * (19429556889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (377507680902887358321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G035082E2AtanDown * q11EdgeS002G035082E2AtanDown) = N3.frac (377507680902887358321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082E2AtanDown ^ 2) = (q11EdgeS002G035082E2AtanDown * q11EdgeS002G035082E2AtanDown) := pow_two q11EdgeS002G035082E2AtanDown
  have hBridge8 : (q11EdgeS002G035082E2AtanDown ^ 2) = N3.frac (377507680902887358321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082E2AtanDown ^ 2)) = N3.frac (-377507680902887358321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (377507680902887358321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082E2AtanH3 = N3.frac (16072614434195824056474319485751796737967717527335) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1cacd6d642ae6ca4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082E2AtanH4 = N3.frac (13294786446632794935543047) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9ea9e1f0d51199b3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-377507680902887358321 : Int) * (13294786446632794935543047 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-557653777729720538030524875330925463934349343 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082E2AtanDown ^ 2)) * q11EdgeS002G035082E2AtanH4) = N3.frac (-557653777729720538030524875330925463934349343) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-557653777729720538030524875330925463934349343 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16072614434195824056474319485751796737967717527335 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G035082E2AtanDown ^ 2)) * q11EdgeS002G035082E2AtanH4)) = N3.frac (16072614434195824056474319485751796737967717527335) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16072614434195824056474319485751796737967717527335 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16072614434195824056474319485751796737967717527335 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G035082E2AtanDown ^ 2)) * q11EdgeS002G035082E2AtanH4)) = q11EdgeS002G035082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082E2AtanDown ^ 2) 3 2 q11EdgeS002G035082E2AtanH4 q11EdgeS002G035082E2AtanH3 q11EdgeS002G035082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_dabc8ed15cac52a8 : q11EdgeS002G035082E2AtanH2 = N3.frac (136016886310930095684948653302209701946317018179852346825597510358245700077) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G035082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082E2AtanH2_exact : hsum (-q11EdgeS002G035082E2AtanDown ^ 2) 2 4 = q11EdgeS002G035082E2AtanH2 := by
  have hBridge1 : q11EdgeS002G035082E2AtanDown = N3.frac (19429556889) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19429556889 : Int) * (19429556889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (377507680902887358321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G035082E2AtanDown * q11EdgeS002G035082E2AtanDown) = N3.frac (377507680902887358321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082E2AtanDown ^ 2) = (q11EdgeS002G035082E2AtanDown * q11EdgeS002G035082E2AtanDown) := pow_two q11EdgeS002G035082E2AtanDown
  have hBridge8 : (q11EdgeS002G035082E2AtanDown ^ 2) = N3.frac (377507680902887358321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082E2AtanDown ^ 2)) = N3.frac (-377507680902887358321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (377507680902887358321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082E2AtanH2 = N3.frac (136016886310930095684948653302209701946317018179852346825597510358245700077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_dabc8ed15cac52a8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082E2AtanH3 = N3.frac (16072614434195824056474319485751796737967717527335) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1cacd6d642ae6ca4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-377507680902887358321 : Int) * (16072614434195824056474319485751796737967717527335 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-6067535401099538593050850999004754479848375914062589953233428257204535 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082E2AtanDown ^ 2)) * q11EdgeS002G035082E2AtanH3) = N3.frac (-6067535401099538593050850999004754479848375914062589953233428257204535) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-6067535401099538593050850999004754479848375914062589953233428257204535 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136016886310930095684948653302209701946317018179852346825597510358245700077 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G035082E2AtanDown ^ 2)) * q11EdgeS002G035082E2AtanH3)) = N3.frac (136016886310930095684948653302209701946317018179852346825597510358245700077) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136016886310930095684948653302209701946317018179852346825597510358245700077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136016886310930095684948653302209701946317018179852346825597510358245700077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G035082E2AtanDown ^ 2)) * q11EdgeS002G035082E2AtanH3)) = q11EdgeS002G035082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082E2AtanDown ^ 2) 2 3 q11EdgeS002G035082E2AtanH3 q11EdgeS002G035082E2AtanH2 q11EdgeS002G035082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_81e9a449491da932 : q11EdgeS002G035082E2AtanH1 = N3.frac (822200966571605769003385777560831402399693828407891673948934121118033654437539226801313264081709609) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G035082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082E2AtanH1_exact : hsum (-q11EdgeS002G035082E2AtanDown ^ 2) 1 5 = q11EdgeS002G035082E2AtanH1 := by
  have hBridge1 : q11EdgeS002G035082E2AtanDown = N3.frac (19429556889) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19429556889 : Int) * (19429556889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (377507680902887358321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G035082E2AtanDown * q11EdgeS002G035082E2AtanDown) = N3.frac (377507680902887358321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082E2AtanDown ^ 2) = (q11EdgeS002G035082E2AtanDown * q11EdgeS002G035082E2AtanDown) := pow_two q11EdgeS002G035082E2AtanDown
  have hBridge8 : (q11EdgeS002G035082E2AtanDown ^ 2) = N3.frac (377507680902887358321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082E2AtanDown ^ 2)) = N3.frac (-377507680902887358321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (377507680902887358321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082E2AtanH1 = N3.frac (822200966571605769003385777560831402399693828407891673948934121118033654437539226801313264081709609) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_81e9a449491da932
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082E2AtanH2 = N3.frac (136016886310930095684948653302209701946317018179852346825597510358245700077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_dabc8ed15cac52a8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-377507680902887358321 : Int) * (136016886310930095684948653302209701946317018179852346825597510358245700077 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-51347419314870906232526438148720574115804233139880826892299297840313329335794985842379796290717 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082E2AtanDown ^ 2)) * q11EdgeS002G035082E2AtanH2) = N3.frac (-51347419314870906232526438148720574115804233139880826892299297840313329335794985842379796290717) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-51347419314870906232526438148720574115804233139880826892299297840313329335794985842379796290717 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822200966571605769003385777560831402399693828407891673948934121118033654437539226801313264081709609 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G035082E2AtanDown ^ 2)) * q11EdgeS002G035082E2AtanH2)) = N3.frac (822200966571605769003385777560831402399693828407891673948934121118033654437539226801313264081709609) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822200966571605769003385777560831402399693828407891673948934121118033654437539226801313264081709609 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822200966571605769003385777560831402399693828407891673948934121118033654437539226801313264081709609 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G035082E2AtanDown ^ 2)) * q11EdgeS002G035082E2AtanH2)) = q11EdgeS002G035082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082E2AtanDown ^ 2) 1 4 q11EdgeS002G035082E2AtanH2 q11EdgeS002G035082E2AtanH1 q11EdgeS002G035082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_27c5885f84d3e0b7 : q11EdgeS002G035082E2AtanH0 = N3.frac (994062740670084287248712916541861406199870791428029151579659123289050337251844340464510847291900010389266851288586634347597) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G035082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082E2AtanH0_exact : hsum (-q11EdgeS002G035082E2AtanDown ^ 2) 0 6 = q11EdgeS002G035082E2AtanH0 := by
  have hBridge1 : q11EdgeS002G035082E2AtanDown = N3.frac (19429556889) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19429556889 : Int) * (19429556889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (377507680902887358321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G035082E2AtanDown * q11EdgeS002G035082E2AtanDown) = N3.frac (377507680902887358321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082E2AtanDown ^ 2) = (q11EdgeS002G035082E2AtanDown * q11EdgeS002G035082E2AtanDown) := pow_two q11EdgeS002G035082E2AtanDown
  have hBridge8 : (q11EdgeS002G035082E2AtanDown ^ 2) = N3.frac (377507680902887358321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082E2AtanDown ^ 2)) = N3.frac (-377507680902887358321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (377507680902887358321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082E2AtanH0 = N3.frac (994062740670084287248712916541861406199870791428029151579659123289050337251844340464510847291900010389266851288586634347597) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_27c5885f84d3e0b7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082E2AtanH1 = N3.frac (822200966571605769003385777560831402399693828407891673948934121118033654437539226801313264081709609) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_81e9a449491da932
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-377507680902887358321 : Int) * (822200966571605769003385777560831402399693828407891673948934121118033654437539226801313264081709609 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-103462393375519768815964679298165417065938811221900860144728979098997224639519467902613720953054713555869920921150602163 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082E2AtanDown ^ 2)) * q11EdgeS002G035082E2AtanH1) = N3.frac (-103462393375519768815964679298165417065938811221900860144728979098997224639519467902613720953054713555869920921150602163) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-103462393375519768815964679298165417065938811221900860144728979098997224639519467902613720953054713555869920921150602163 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994062740670084287248712916541861406199870791428029151579659123289050337251844340464510847291900010389266851288586634347597 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G035082E2AtanDown ^ 2)) * q11EdgeS002G035082E2AtanH1)) = N3.frac (994062740670084287248712916541861406199870791428029151579659123289050337251844340464510847291900010389266851288586634347597) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994062740670084287248712916541861406199870791428029151579659123289050337251844340464510847291900010389266851288586634347597 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994062740670084287248712916541861406199870791428029151579659123289050337251844340464510847291900010389266851288586634347597 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G035082E2AtanDown ^ 2)) * q11EdgeS002G035082E2AtanH1)) = q11EdgeS002G035082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082E2AtanDown ^ 2) 0 5 q11EdgeS002G035082E2AtanH1 q11EdgeS002G035082E2AtanH0 q11EdgeS002G035082E2AtanH1_exact hBridge33
theorem q11EdgeS002G035082E2AtanP0_exact : (q11EdgeS002G035082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G035082E2AtanP0 := by
  have hBridge1 : q11EdgeS002G035082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G035082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_081d456d65c96ed3 : q11EdgeS002G035082E2AtanP1 = N3.frac (377507680902887358321) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G035082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082E2AtanP1_exact : (q11EdgeS002G035082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G035082E2AtanP1 := by
  have hBridge1 : q11EdgeS002G035082E2AtanP1 = N3.frac (377507680902887358321) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_081d456d65c96ed3
  have hBridge2 : q11EdgeS002G035082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G035082E2AtanDown = N3.frac (19429556889) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19429556889 : Int) * (19429556889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (377507680902887358321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G035082E2AtanDown * q11EdgeS002G035082E2AtanDown) = N3.frac (377507680902887358321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082E2AtanDown ^ 2) = (q11EdgeS002G035082E2AtanDown * q11EdgeS002G035082E2AtanDown) := pow_two q11EdgeS002G035082E2AtanDown
  have hBridge10 : (q11EdgeS002G035082E2AtanDown ^ 2) = N3.frac (377507680902887358321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (377507680902887358321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (377507680902887358321 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082E2AtanP0 * (q11EdgeS002G035082E2AtanDown ^ 2)) = N3.frac (377507680902887358321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (377507680902887358321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (377507680902887358321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082E2AtanP0 * (q11EdgeS002G035082E2AtanDown ^ 2)) = q11EdgeS002G035082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082E2AtanDown ^ 2) 0 q11EdgeS002G035082E2AtanP0 q11EdgeS002G035082E2AtanP1 q11EdgeS002G035082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_33d3afb5906060b0 : q11EdgeS002G035082E2AtanP2 = N3.frac (142512049140676224697384392375873847939041) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G035082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082E2AtanP2_exact : (q11EdgeS002G035082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G035082E2AtanP2 := by
  have hBridge1 : q11EdgeS002G035082E2AtanP2 = N3.frac (142512049140676224697384392375873847939041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_33d3afb5906060b0
  have hBridge2 : q11EdgeS002G035082E2AtanP1 = N3.frac (377507680902887358321) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_081d456d65c96ed3
  have hBridge3 : q11EdgeS002G035082E2AtanDown = N3.frac (19429556889) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19429556889 : Int) * (19429556889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (377507680902887358321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G035082E2AtanDown * q11EdgeS002G035082E2AtanDown) = N3.frac (377507680902887358321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082E2AtanDown ^ 2) = (q11EdgeS002G035082E2AtanDown * q11EdgeS002G035082E2AtanDown) := pow_two q11EdgeS002G035082E2AtanDown
  have hBridge10 : (q11EdgeS002G035082E2AtanDown ^ 2) = N3.frac (377507680902887358321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (377507680902887358321 : Int) * (377507680902887358321 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (142512049140676224697384392375873847939041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082E2AtanP1 * (q11EdgeS002G035082E2AtanDown ^ 2)) = N3.frac (142512049140676224697384392375873847939041) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (142512049140676224697384392375873847939041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (142512049140676224697384392375873847939041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082E2AtanP1 * (q11EdgeS002G035082E2AtanDown ^ 2)) = q11EdgeS002G035082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082E2AtanDown ^ 2) 1 q11EdgeS002G035082E2AtanP1 q11EdgeS002G035082E2AtanP2 q11EdgeS002G035082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b5fde46f0c2aad00 : q11EdgeS002G035082E2AtanP3 = N3.frac (53799393171815002794205978658618635978688620794509978732110161) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G035082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082E2AtanP3_exact : (q11EdgeS002G035082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G035082E2AtanP3 := by
  have hBridge1 : q11EdgeS002G035082E2AtanP3 = N3.frac (53799393171815002794205978658618635978688620794509978732110161) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b5fde46f0c2aad00
  have hBridge2 : q11EdgeS002G035082E2AtanP2 = N3.frac (142512049140676224697384392375873847939041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_33d3afb5906060b0
  have hBridge3 : q11EdgeS002G035082E2AtanDown = N3.frac (19429556889) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19429556889 : Int) * (19429556889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (377507680902887358321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G035082E2AtanDown * q11EdgeS002G035082E2AtanDown) = N3.frac (377507680902887358321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082E2AtanDown ^ 2) = (q11EdgeS002G035082E2AtanDown * q11EdgeS002G035082E2AtanDown) := pow_two q11EdgeS002G035082E2AtanDown
  have hBridge10 : (q11EdgeS002G035082E2AtanDown ^ 2) = N3.frac (377507680902887358321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (142512049140676224697384392375873847939041 : Int) * (377507680902887358321 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (53799393171815002794205978658618635978688620794509978732110161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082E2AtanP2 * (q11EdgeS002G035082E2AtanDown ^ 2)) = N3.frac (53799393171815002794205978658618635978688620794509978732110161) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (53799393171815002794205978658618635978688620794509978732110161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (53799393171815002794205978658618635978688620794509978732110161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082E2AtanP2 * (q11EdgeS002G035082E2AtanDown ^ 2)) = q11EdgeS002G035082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082E2AtanDown ^ 2) 2 q11EdgeS002G035082E2AtanP2 q11EdgeS002G035082E2AtanP3 q11EdgeS002G035082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_46db5ba12de45c85 : q11EdgeS002G035082E2AtanP4 = N3.frac (20309684150274515074207109591320502948903953996313714090986271260645316203251999681) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G035082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082E2AtanP4_exact : (q11EdgeS002G035082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G035082E2AtanP4 := by
  have hBridge1 : q11EdgeS002G035082E2AtanP4 = N3.frac (20309684150274515074207109591320502948903953996313714090986271260645316203251999681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_46db5ba12de45c85
  have hBridge2 : q11EdgeS002G035082E2AtanP3 = N3.frac (53799393171815002794205978658618635978688620794509978732110161) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b5fde46f0c2aad00
  have hBridge3 : q11EdgeS002G035082E2AtanDown = N3.frac (19429556889) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19429556889 : Int) * (19429556889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (377507680902887358321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G035082E2AtanDown * q11EdgeS002G035082E2AtanDown) = N3.frac (377507680902887358321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082E2AtanDown ^ 2) = (q11EdgeS002G035082E2AtanDown * q11EdgeS002G035082E2AtanDown) := pow_two q11EdgeS002G035082E2AtanDown
  have hBridge10 : (q11EdgeS002G035082E2AtanDown ^ 2) = N3.frac (377507680902887358321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (53799393171815002794205978658618635978688620794509978732110161 : Int) * (377507680902887358321 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (20309684150274515074207109591320502948903953996313714090986271260645316203251999681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082E2AtanP3 * (q11EdgeS002G035082E2AtanDown ^ 2)) = N3.frac (20309684150274515074207109591320502948903953996313714090986271260645316203251999681) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20309684150274515074207109591320502948903953996313714090986271260645316203251999681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (20309684150274515074207109591320502948903953996313714090986271260645316203251999681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082E2AtanP3 * (q11EdgeS002G035082E2AtanDown ^ 2)) = q11EdgeS002G035082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082E2AtanDown ^ 2) 3 q11EdgeS002G035082E2AtanP3 q11EdgeS002G035082E2AtanP4 q11EdgeS002G035082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3d05ba438d8c7c26 : q11EdgeS002G035082E2AtanP5 = N3.frac (7667061763440260619564194283645301667218201033556100224754936463051556918758042851430985581438824695601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G035082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082E2AtanP5_exact : (q11EdgeS002G035082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G035082E2AtanP5 := by
  have hBridge1 : q11EdgeS002G035082E2AtanP5 = N3.frac (7667061763440260619564194283645301667218201033556100224754936463051556918758042851430985581438824695601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3d05ba438d8c7c26
  have hBridge2 : q11EdgeS002G035082E2AtanP4 = N3.frac (20309684150274515074207109591320502948903953996313714090986271260645316203251999681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_46db5ba12de45c85
  have hBridge3 : q11EdgeS002G035082E2AtanDown = N3.frac (19429556889) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19429556889 : Int) * (19429556889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (377507680902887358321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G035082E2AtanDown * q11EdgeS002G035082E2AtanDown) = N3.frac (377507680902887358321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082E2AtanDown ^ 2) = (q11EdgeS002G035082E2AtanDown * q11EdgeS002G035082E2AtanDown) := pow_two q11EdgeS002G035082E2AtanDown
  have hBridge10 : (q11EdgeS002G035082E2AtanDown ^ 2) = N3.frac (377507680902887358321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20309684150274515074207109591320502948903953996313714090986271260645316203251999681 : Int) * (377507680902887358321 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (7667061763440260619564194283645301667218201033556100224754936463051556918758042851430985581438824695601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082E2AtanP4 * (q11EdgeS002G035082E2AtanDown ^ 2)) = N3.frac (7667061763440260619564194283645301667218201033556100224754936463051556918758042851430985581438824695601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7667061763440260619564194283645301667218201033556100224754936463051556918758042851430985581438824695601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (7667061763440260619564194283645301667218201033556100224754936463051556918758042851430985581438824695601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082E2AtanP4 * (q11EdgeS002G035082E2AtanDown ^ 2)) = q11EdgeS002G035082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082E2AtanDown ^ 2) 4 q11EdgeS002G035082E2AtanP4 q11EdgeS002G035082E2AtanP5 q11EdgeS002G035082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_edb45e99704cd19f : q11EdgeS002G035082E2AtanP6 = N3.frac (2894374705655534746763566322782281922330990522429144121572093841197697925517116686987915769263062619033780355358203839445921) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G035082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082E2AtanP6_exact : (q11EdgeS002G035082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G035082E2AtanP6 := by
  have hBridge1 : q11EdgeS002G035082E2AtanP6 = N3.frac (2894374705655534746763566322782281922330990522429144121572093841197697925517116686987915769263062619033780355358203839445921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_edb45e99704cd19f
  have hBridge2 : q11EdgeS002G035082E2AtanP5 = N3.frac (7667061763440260619564194283645301667218201033556100224754936463051556918758042851430985581438824695601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3d05ba438d8c7c26
  have hBridge3 : q11EdgeS002G035082E2AtanDown = N3.frac (19429556889) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19429556889 : Int) * (19429556889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (377507680902887358321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G035082E2AtanDown * q11EdgeS002G035082E2AtanDown) = N3.frac (377507680902887358321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082E2AtanDown ^ 2) = (q11EdgeS002G035082E2AtanDown * q11EdgeS002G035082E2AtanDown) := pow_two q11EdgeS002G035082E2AtanDown
  have hBridge10 : (q11EdgeS002G035082E2AtanDown ^ 2) = N3.frac (377507680902887358321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7667061763440260619564194283645301667218201033556100224754936463051556918758042851430985581438824695601 : Int) * (377507680902887358321 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2894374705655534746763566322782281922330990522429144121572093841197697925517116686987915769263062619033780355358203839445921 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082E2AtanP5 * (q11EdgeS002G035082E2AtanDown ^ 2)) = N3.frac (2894374705655534746763566322782281922330990522429144121572093841197697925517116686987915769263062619033780355358203839445921) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2894374705655534746763566322782281922330990522429144121572093841197697925517116686987915769263062619033780355358203839445921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2894374705655534746763566322782281922330990522429144121572093841197697925517116686987915769263062619033780355358203839445921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082E2AtanP5 * (q11EdgeS002G035082E2AtanDown ^ 2)) = q11EdgeS002G035082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082E2AtanDown ^ 2) 5 q11EdgeS002G035082E2AtanP5 q11EdgeS002G035082E2AtanP6 q11EdgeS002G035082E2AtanP5_exact hBridge19
def q11EdgeS002G035082E2AtanSeries : QI := ⟨((303542633390726836263631514937191715858175860309540533207842875225441294454515387216401012186054879099532409054605585915969321127328854014667587866157942900039 : Rat) / (5005 * 2 ^ 520)), ((303542633406351187758006358097117854961938626038598054532076853855570682839800254764833784961636558664993260215191236098259383625533486533195382747233470053049 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G035082E2AtanShifted : QI := ⟨((788556795542614523629046946983987118496958510266942365583119469735429954532604867212883024587326420012958898921221714267449262656702933813649115464803377362397483835181587607 : Rat) / (477313995361328125 * 2 ^ 520)), ((157711359108820915580750833780502619887660458394917531722780257252535247997514749999641511888291133799571637356062521797240629709484313366538525421757917027772598392589420309 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G035082E2AtanPositive : QI := ⟨((356985818190301238418648469060950679155215826359125280674726016673522910984367508947216398060595251789021180999445324745208908411843066531397113955544637286527066490347157739 : Rat) / (95462799072265625 * 2 ^ 520)), ((1784929090952996246376141227219539471747130920719582763282834046615083610012488364170067099982608206003600576262363093598068521876963184753729647606215472405216795219793716073 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS002G035082E2AtanValue : QI := ⟨((598947677013 : Rat) / 549755813888), ((299473838507 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_2fc4c3ce9defb085 : q11EdgeS002G035082E2AtanSeries.lo = N3.frac (303542633390726836263631514937191715858175860309540533207842875225441294454515387216401012186054879099532409054605585915969321127328854014667587866157942900039) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G035082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3b8cdb6d89bcc36b : q11EdgeS002G035082E2AtanSeries.hi = N3.frac (303542633406351187758006358097117854961938626038598054532076853855570682839800254764833784961636558664993260215191236098259383625533486533195382747233470053049) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G035082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082E2AtanSeries_exact : atser q11EdgeS002G035082E2AtanRatio = q11EdgeS002G035082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G035082E2AtanRatio q11EdgeS002G035082E2AtanDown q11EdgeS002G035082E2AtanUp q11EdgeS002G035082E2AtanH0 q11EdgeS002G035082E2AtanP6 q11EdgeS002G035082E2AtanSeries
    q11EdgeS002G035082E2AtanDown_exact q11EdgeS002G035082E2AtanUp_exact q11EdgeS002G035082E2AtanH0_exact q11EdgeS002G035082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082E2AtanDown = N3.frac (19429556889) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G035082E2AtanUp = N3.frac (9714778445) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G035082E2AtanH0 = N3.frac (994062740670084287248712916541861406199870791428029151579659123289050337251844340464510847291900010389266851288586634347597) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_27c5885f84d3e0b7
  have hBridge7 : q11EdgeS002G035082E2AtanP6 = N3.frac (2894374705655534746763566322782281922330990522429144121572093841197697925517116686987915769263062619033780355358203839445921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_edb45e99704cd19f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (19429556889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19429556889 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G035082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (19429556889 : Int) * (994062740670084287248712916541861406199870791428029151579659123289050337251844340464510847291900010389266851288586634347597 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (19314198571084656639523884903979205341713926846500345949767391151172468318419345533227898193015562840757951322113496968461677311945733 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G035082E2AtanDown * q11EdgeS002G035082E2AtanH0) = N3.frac (19314198571084656639523884903979205341713926846500345949767391151172468318419345533227898193015562840757951322113496968461677311945733) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (19429556889 : Int) * (2894374705655534746763566322782281922330990522429144121572093841197697925517116686987915769263062619033780355358203839445921 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (56236418001616842399958920501022883371166259843256886181664929402397203739672103413082915494436872762886169627162857471372744308499769 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G035082E2AtanDown * q11EdgeS002G035082E2AtanP6) = N3.frac (56236418001616842399958920501022883371166259843256886181664929402397203739672103413082915494436872762886169627162857471372744308499769) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (56236418001616842399958920501022883371166259843256886181664929402397203739672103413082915494436872762886169627162857471372744308499769 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (56236418001616842399958920501022883371166259843256886181664929402397203739672103413082915494436872762886169627162857471372744308499769 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G035082E2AtanDown * q11EdgeS002G035082E2AtanP6) / (13 : Rat)) = N3.frac (56236418001616842399958920501022883371166259843256886181664929402397203739672103413082915494436872762886169627162857471372744308499769) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((19314198571084656639523884903979205341713926846500345949767391151172468318419345533227898193015562840757951322113496968461677311945733 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (56236418001616842399958920501022883371166259843256886181664929402397203739672103413082915494436872762886169627162857471372744308499769 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (303542633390726836263631514937191715858175860309540533207842875225441294454515387216401012186054879099532409054605585915969321127328854014667587866157942900039 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G035082E2AtanDown * q11EdgeS002G035082E2AtanH0) - ((q11EdgeS002G035082E2AtanDown * q11EdgeS002G035082E2AtanP6) / (13 : Rat))) = N3.frac (303542633390726836263631514937191715858175860309540533207842875225441294454515387216401012186054879099532409054605585915969321127328854014667587866157942900039) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((19314198571084656639523884903979205341713926846500345949767391151172468318419345533227898193015562840757951322113496968461677311945733 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (56236418001616842399958920501022883371166259843256886181664929402397203739672103413082915494436872762886169627162857471372744308499769 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (303542633390726836263674816979052960826823828678326320828038673245520602256875269212040858032934426619160482899536302307996743477941769414920544879275487722169 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G035082E2AtanDown * q11EdgeS002G035082E2AtanH0) + ((q11EdgeS002G035082E2AtanDown * q11EdgeS002G035082E2AtanP6) / (13 : Rat))) = N3.frac (303542633390726836263674816979052960826823828678326320828038673245520602256875269212040858032934426619160482899536302307996743477941769414920544879275487722169) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((9714778445 : Int) * 1099511627776 - (19429556889 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G035082E2AtanUp - q11EdgeS002G035082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((303542633390726836263674816979052960826823828678326320828038673245520602256875269212040858032934426619160482899536302307996743477941769414920544879275487722169 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (303542633406351187758006358097117854961938626038598054532076853855570682839800254764833784961636558664993260215191236098259383625533486533195382747233470053049 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G035082E2AtanDown * q11EdgeS002G035082E2AtanH0) + ((q11EdgeS002G035082E2AtanDown * q11EdgeS002G035082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G035082E2AtanUp - q11EdgeS002G035082E2AtanDown)) = N3.frac (303542633406351187758006358097117854961938626038598054532076853855570682839800254764833784961636558664993260215191236098259383625533486533195382747233470053049) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G035082E2AtanSeries.lo = N3.frac (303542633390726836263631514937191715858175860309540533207842875225441294454515387216401012186054879099532409054605585915969321127328854014667587866157942900039) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2fc4c3ce9defb085
  have hBridge52 : q11EdgeS002G035082E2AtanSeries.hi = N3.frac (303542633406351187758006358097117854961938626038598054532076853855570682839800254764833784961636558664993260215191236098259383625533486533195382747233470053049) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3b8cdb6d89bcc36b
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (303542633390726836263631514937191715858175860309540533207842875225441294454515387216401012186054879099532409054605585915969321127328854014667587866157942900039 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (303542633390726836263631514937191715858175860309540533207842875225441294454515387216401012186054879099532409054605585915969321127328854014667587866157942900039 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G035082E2AtanDown * q11EdgeS002G035082E2AtanH0) - ((q11EdgeS002G035082E2AtanDown * q11EdgeS002G035082E2AtanP6) / (13 : Rat))) = q11EdgeS002G035082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (303542633406351187758006358097117854961938626038598054532076853855570682839800254764833784961636558664993260215191236098259383625533486533195382747233470053049 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (303542633406351187758006358097117854961938626038598054532076853855570682839800254764833784961636558664993260215191236098259383625533486533195382747233470053049 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G035082E2AtanDown * q11EdgeS002G035082E2AtanH0) + ((q11EdgeS002G035082E2AtanDown * q11EdgeS002G035082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G035082E2AtanUp - q11EdgeS002G035082E2AtanDown)) = q11EdgeS002G035082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_53109d37861ca791 : q11EdgeS002G035082E2AtanShifted.lo = N3.frac (788556795542614523629046946983987118496958510266942365583119469735429954532604867212883024587326420012958898921221714267449262656702933813649115464803377362397483835181587607) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G035082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7531a5b22985ff67 : q11EdgeS002G035082E2AtanShifted.hi = N3.frac (157711359108820915580750833780502619887660458394917531722780257252535247997514749999641511888291133799571637356062521797240629709484313366538525421757917027772598392589420309) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G035082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082E2AtanShifted_exact : atanS q11EdgeS002G035082E2AtanReduced = q11EdgeS002G035082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G035082E2AtanReduced q11EdgeS002G035082E2AtanRatio q11EdgeS002G035082E2AtanIndex q11EdgeS002G035082E2AtanSeries q11EdgeS002G035082E2AtanShifted
    q11EdgeS002G035082E2AtanIndex_exact q11EdgeS002G035082E2AtanRatio_exact q11EdgeS002G035082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G035082E2AtanSeries.lo = N3.frac (303542633390726836263631514937191715858175860309540533207842875225441294454515387216401012186054879099532409054605585915969321127328854014667587866157942900039) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2fc4c3ce9defb085
  have hBridge9 : q11EdgeS002G035082E2AtanSeries.hi = N3.frac (303542633406351187758006358097117854961938626038598054532076853855570682839800254764833784961636558664993260215191236098259383625533486533195382747233470053049) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3b8cdb6d89bcc36b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (303542633390726836263631514937191715858175860309540533207842875225441294454515387216401012186054879099532409054605585915969321127328854014667587866157942900039 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (788556795542614523629046946983987118496958510266942365583119469735429954532604867212883024587326420012958898921221714267449262656702933813649115464803377362397483835181587607 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS002G035082E2AtanSeries.lo) = N3.frac (788556795542614523629046946983987118496958510266942365583119469735429954532604867212883024587326420012958898921221714267449262656702933813649115464803377362397483835181587607) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (303542633406351187758006358097117854961938626038598054532076853855570682839800254764833784961636558664993260215191236098259383625533486533195382747233470053049 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (157711359108820915580750833780502619887660458394917531722780257252535247997514749999641511888291133799571637356062521797240629709484313366538525421757917027772598392589420309 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS002G035082E2AtanSeries.hi) = N3.frac (157711359108820915580750833780502619887660458394917531722780257252535247997514749999641511888291133799571637356062521797240629709484313366538525421757917027772598392589420309) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G035082E2AtanShifted.lo = N3.frac (788556795542614523629046946983987118496958510266942365583119469735429954532604867212883024587326420012958898921221714267449262656702933813649115464803377362397483835181587607) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_53109d37861ca791
  have hBridge21 : q11EdgeS002G035082E2AtanShifted.hi = N3.frac (157711359108820915580750833780502619887660458394917531722780257252535247997514749999641511888291133799571637356062521797240629709484313366538525421757917027772598392589420309) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7531a5b22985ff67
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (788556795542614523629046946983987118496958510266942365583119469735429954532604867212883024587326420012958898921221714267449262656702933813649115464803377362397483835181587607 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (788556795542614523629046946983987118496958510266942365583119469735429954532604867212883024587326420012958898921221714267449262656702933813649115464803377362397483835181587607 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS002G035082E2AtanSeries.lo) = q11EdgeS002G035082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (157711359108820915580750833780502619887660458394917531722780257252535247997514749999641511888291133799571637356062521797240629709484313366538525421757917027772598392589420309 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (157711359108820915580750833780502619887660458394917531722780257252535247997514749999641511888291133799571637356062521797240629709484313366538525421757917027772598392589420309 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS002G035082E2AtanSeries.hi) = q11EdgeS002G035082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G035082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_8cd9686332e60738 : q11EdgeS002G035082E2AtanPositive.lo = N3.frac (356985818190301238418648469060950679155215826359125280674726016673522910984367508947216398060595251789021180999445324745208908411843066531397113955544637286527066490347157739) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G035082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1820d2fdbb308575 : q11EdgeS002G035082E2AtanPositive.hi = N3.frac (1784929090952996246376141227219539471747130920719582763282834046615083610012488364170067099982608206003600576262363093598068521876963184753729647606215472405216795219793716073) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G035082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082E2AtanPositive_exact : atanP q11EdgeS002G035082E2AtanMagnitude = q11EdgeS002G035082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G035082E2AtanMagnitude q11EdgeS002G035082E2AtanReduced q11EdgeS002G035082E2AtanShifted q11EdgeS002G035082E2AtanPositive
    q11EdgeS002G035082E2AtanReduced_exact q11EdgeS002G035082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082E2AtanMagnitude = N3.frac (1947185715809872672801) (1016987362650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1016987362650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1016987362649999999999 rfl
  have hInt7 : (1 : Int) * 1016987362650000000000 < (1947185715809872672801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 930198353159872672800 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G035082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G035082E2AtanShifted.lo = N3.frac (788556795542614523629046946983987118496958510266942365583119469735429954532604867212883024587326420012958898921221714267449262656702933813649115464803377362397483835181587607) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_53109d37861ca791
  have hBridge24 : q11EdgeS002G035082E2AtanShifted.hi = N3.frac (157711359108820915580750833780502619887660458394917531722780257252535247997514749999641511888291133799571637356062521797240629709484313366538525421757917027772598392589420309) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7531a5b22985ff67
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) - (157711359108820915580750833780502619887660458394917531722780257252535247997514749999641511888291133799571637356062521797240629709484313366538525421757917027772598392589420309 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (356985818190301238418648469060950679155215826359125280674726016673522910984367508947216398060595251789021180999445324745208908411843066531397113955544637286527066490347157739 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G035082E2AtanShifted.hi) = N3.frac (356985818190301238418648469060950679155215826359125280674726016673522910984367508947216398060595251789021180999445324745208908411843066531397113955544637286527066490347157739) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (788556795542614523629046946983987118496958510266942365583119469735429954532604867212883024587326420012958898921221714267449262656702933813649115464803377362397483835181587607 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1784929090952996246376141227219539471747130920719582763282834046615083610012488364170067099982608206003600576262363093598068521876963184753729647606215472405216795219793716073 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G035082E2AtanShifted.lo) = N3.frac (1784929090952996246376141227219539471747130920719582763282834046615083610012488364170067099982608206003600576262363093598068521876963184753729647606215472405216795219793716073) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G035082E2AtanPositive.lo = N3.frac (356985818190301238418648469060950679155215826359125280674726016673522910984367508947216398060595251789021180999445324745208908411843066531397113955544637286527066490347157739) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8cd9686332e60738
  have hBridge46 : q11EdgeS002G035082E2AtanPositive.hi = N3.frac (1784929090952996246376141227219539471747130920719582763282834046615083610012488364170067099982608206003600576262363093598068521876963184753729647606215472405216795219793716073) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1820d2fdbb308575
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (356985818190301238418648469060950679155215826359125280674726016673522910984367508947216398060595251789021180999445324745208908411843066531397113955544637286527066490347157739 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (356985818190301238418648469060950679155215826359125280674726016673522910984367508947216398060595251789021180999445324745208908411843066531397113955544637286527066490347157739 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G035082E2AtanShifted.hi) = q11EdgeS002G035082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1784929090952996246376141227219539471747130920719582763282834046615083610012488364170067099982608206003600576262363093598068521876963184753729647606215472405216795219793716073 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1784929090952996246376141227219539471747130920719582763282834046615083610012488364170067099982608206003600576262363093598068521876963184753729647606215472405216795219793716073 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G035082E2AtanShifted.lo) = q11EdgeS002G035082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G035082E2AtanValue_exact : atanI q11EdgeS002G035082E2AtanArgument = q11EdgeS002G035082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G035082E2AtanArgument q11EdgeS002G035082E2AtanMagnitude q11EdgeS002G035082E2AtanPositive q11EdgeS002G035082E2AtanValue
    q11EdgeS002G035082E2AtanMagnitude_exact q11EdgeS002G035082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082E2AtanArgument = N3.frac (1947185715809872672801) (1016987362650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1016987362650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1016987362649999999999 rfl
  have hInt7 : (0 : Int) * 1016987362650000000000 ≤ (1947185715809872672801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1947185715809872672801 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G035082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G035082E2AtanPositive.lo = N3.frac (356985818190301238418648469060950679155215826359125280674726016673522910984367508947216398060595251789021180999445324745208908411843066531397113955544637286527066490347157739) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8cd9686332e60738
  have hBridge10 : q11EdgeS002G035082E2AtanPositive.hi = N3.frac (1784929090952996246376141227219539471747130920719582763282834046615083610012488364170067099982608206003600576262363093598068521876963184753729647606215472405216795219793716073) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1820d2fdbb308575
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1197895354026 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (356985818190301238418648469060950679155215826359125280674726016673522910984367508947216398060595251789021180999445324745208908411843066531397113955544637286527066490347157739 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 140970325937794699539926593233659972712028653322616428299162244683162960850945581157856501352519793764491662580262080699566010789469297527926968706458213083786796942925758464 rfl
  have hInt13 : (356985818190301238418648469060950679155215826359125280674726016673522910984367508947216398060595251789021180999445324745208908411843066531397113955544637286527066490347157739 : Int) * 1099511627776 < ((1197895354026 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 186696073912609101648393695418782702424857215486294357128115221263260032169162341785958834889303212366312094500906682408456636590773830316711216905238324516213203057074241535 rfl
  have hBridge14 : (rdn q11EdgeS002G035082E2AtanPositive.lo) = N3.frac (1197895354026) 1099511627776 := root129_rdn_cert (1197895354026 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1197895354028 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1784929090952996246376141227219539471747130920719582763282834046615083610012488364170067099982608206003600576262363093598068521876963184753729647606215472405216795219793716073 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 704851640501704545894877636656838782451738688325085408974603768593801554243411209468221808411215029120652795266935041075429490264906491310028617046143810289444454360204443647 rfl
  have hInt17 : (1784929090952996246376141227219539471747130920719582763282834046615083610012488364170067099982608206003600576262363093598068521876963184753729647606215472405216795219793716073 : Int) * 1099511627776 ≤ (1197895354028 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 933480358750314460046723806605374593232690655719468518161783561138313410857128405250854872797900001533365990138908774464683746636309147913162311012338877710555545639795556352 rfl
  have hBridge18 : (rup q11EdgeS002G035082E2AtanPositive.hi) = N3.frac (1197895354028) 1099511627776 := root129_rup_cert (1197895354028 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G035082E2AtanValue.lo = N3.frac (598947677013) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G035082E2AtanValue.hi = N3.frac (299473838507) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1197895354026 : Int) * 549755813888 = (598947677013 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G035082E2AtanPositive.lo) = q11EdgeS002G035082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1197895354028 : Int) * 274877906944 = (299473838507 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G035082E2AtanPositive.hi) = q11EdgeS002G035082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G035082E2 : EV := ⟨⟨((-535844709737 : Rat) / 1099511627776), ((-267922354865 : Rat) / 549755813888)⟩, ⟨((-1825866881883 : Rat) / 2199023255552), ((-28529170029 : Rat) / 34359738368)⟩, ⟨((598947677013 : Rat) / 549755813888), ((299473838507 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G035082E2AtU_exact : edge q11EdgeS002G035082E2U q11EdgeS002G035082Y = q11EdgeS002G035082E2 := by
  refine q11Edge082_exact q11EdgeS002G035082E2U q11EdgeS002G035082Y q11EdgeS002G035082E2LogArgument q11EdgeS002G035082E2AtanArgument q11EdgeS002G035082E2LogValue q11EdgeS002G035082E2AtanValue q11EdgeS002G035082E2
    q11EdgeS002G035082E2LogArgument_exact q11EdgeS002G035082E2AtanArgument_exact q11EdgeS002G035082E2LogValue_exact q11EdgeS002G035082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082E2U = N3.frac (1947185715809872672801) (5039444834987502245000) := rfl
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
  have hInt17 : 0 < (5039444834987502245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5039444834987502244999 rfl
  have hInt18 : (0 : Int) * 5039444834987502245000 ≤ (1947185715809872672801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1947185715809872672801 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G035082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1007888966997500449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1007888966997500448 rfl
  have hInt22 : (0 : Int) * 1007888966997500449 ≤ (203397472530000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 203397472530000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G035082E2LogValue.lo = N3.frac (-1825866881883) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G035082E2LogValue.hi = N3.frac (-28529170029) (17179869184) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1825866881883 : Int) * (2199023255552 : Int) = (-1825866881883 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082E2LogValue.lo) = N3.frac (-1825866881883) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-28529170029 : Int) * (34359738368 : Int) = (-28529170029 : Int) * 2 * 17179869184 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082E2LogValue.hi) = N3.frac (-28529170029) (34359738368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G035082E2AtanValue.lo = N3.frac (598947677013) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G035082E2AtanValue.hi = N3.frac (299473838507) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1825866881883 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4024890137435 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4024890137435) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2216371277441785724006561742848000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1947185715809872672801 : Int) * (-4024890137435 : Int) * (2216371277441785724006561742848000 : Int) = (-1567441716663493454871973535281087 : Int) * 5039444834987502245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G035082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082E2LogValue.lo) - (1 : Rat))) = N3.frac (-1567441716663493454871973535281087) (2216371277441785724006561742848000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4328850151253487742200315904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (203397472530000000 : Int) * (598947677013 : Int) * (4328850151253487742200315904 : Int) = (951753466266867030881953125 : Int) * 1007888966997500449 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G035082Y * q11EdgeS002G035082E2AtanValue.lo) = N3.frac (951753466266867030881953125) (4328850151253487742200315904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2216371277441785724006561742848000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4328850151253487742200315904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2216371277441785724006561742848000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1567441716663493454871973535281087 : Int) * 4328850151253487742200315904 + (951753466266867030881953125 : Int) * 2216371277441785724006561742848000) * (2216371277441785724006561742848000 : Int) = (-1080143941934857535060413535281087 : Int) * 2216371277441785724006561742848000 * 4328850151253487742200315904 := rfl
  have hBridge57 : ((q11EdgeS002G035082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082E2AtanValue.lo)) = N3.frac (-1080143941934857535060413535281087) (2216371277441785724006561742848000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-28529170029 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-62888908397 : Int) * 34359738368 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082E2LogValue.hi) - (1 : Rat)) = N3.frac (-62888908397) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (173154006050139509688012636160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1947185715809872672801 : Int) * (-62888908397 : Int) * (173154006050139509688012636160000 : Int) = (-122456384113513957188015642409997 : Int) * 5039444834987502245000 * 34359738368 := rfl
  have hBridge67 : (q11EdgeS002G035082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082E2LogValue.hi) - (1 : Rat))) = N3.frac (-122456384113513957188015642409997) (173154006050139509688012636160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2164425075626743871100157952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (203397472530000000 : Int) * (299473838507 : Int) * (2164425075626743871100157952 : Int) = (475876733134228036818046875 : Int) * 1007888966997500449 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G035082Y * q11EdgeS002G035082E2AtanValue.hi) = N3.frac (475876733134228036818046875) (2164425075626743871100157952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (173154006050139509688012636160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2164425075626743871100157952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (173154006050139509688012636160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-122456384113513957188015642409997 : Int) * 2164425075626743871100157952 + (475876733134228036818046875 : Int) * 173154006050139509688012636160000) * (173154006050139509688012636160000 : Int) = (-84386245462775714242571892409997 : Int) * 173154006050139509688012636160000 * 2164425075626743871100157952 := rfl
  have hBridge77 : ((q11EdgeS002G035082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082E2AtanValue.hi)) = N3.frac (-84386245462775714242571892409997) (173154006050139509688012636160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2216371277441785724006561742848000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-535844709737 : Int) * 2216371277441785724006561742848000 ≤ (-1080143941934857535060413535281087 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1037131866312193103144622634303488 rfl
  have hInt80 : (-1080143941934857535060413535281087 : Int) * 1099511627776 < ((-535844709737 : Int)+1) * 2216371277441785724006561742848000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1179239411129592620861939108544511 rfl
  have hBridge81 : (rdn ((q11EdgeS002G035082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082E2AtanValue.lo))) = N3.frac (-535844709737) 1099511627776 := root129_rdn_cert (-535844709737 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (173154006050139509688012636160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-535844709730 : Int)-1) * 173154006050139509688012636160000 < (-84386245462775714242571892409997 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15203418776545052994773427683327 rfl
  have hInt84 : (-84386245462775714242571892409997 : Int) * 1099511627776 ≤ (-535844709730 : Int) * 173154006050139509688012636160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 157950587273594456693239208476672 rfl
  have hBridge85 : (rup ((q11EdgeS002G035082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082E2AtanValue.hi))) = N3.frac (-535844709730) 1099511627776 := root129_rup_cert (-535844709730 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G035082E2.g.lo = N3.frac (-535844709737) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-535844709737 : Int) * 1099511627776 = (-535844709737 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G035082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082E2AtanValue.lo))) = q11EdgeS002G035082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G035082E2.g.hi = N3.frac (-267922354865) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-535844709730 : Int) * 549755813888 = (-267922354865 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G035082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082E2AtanValue.hi))) = q11EdgeS002G035082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G035082E2.l.lo = N3.frac (-1825866881883) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1825866881883 : Int) * 2199023255552 = (-1825866881883 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082E2LogValue.lo) = q11EdgeS002G035082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G035082E2.l.hi = N3.frac (-28529170029) (34359738368) := rfl
  have hInt102 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-28529170029 : Int) * 34359738368 = (-28529170029 : Int) * 34359738368 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082E2LogValue.hi) = q11EdgeS002G035082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G035082E2.a.lo = N3.frac (598947677013) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (598947677013 : Int) * 549755813888 = (598947677013 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G035082E2AtanValue.lo = q11EdgeS002G035082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G035082E2.a.hi = N3.frac (299473838507) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (299473838507 : Int) * 274877906944 = (299473838507 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G035082E2AtanValue.hi = q11EdgeS002G035082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G035082E2_exact : edge (q11EdgeS002G035082X - 2) q11EdgeS002G035082Y = q11EdgeS002G035082E2 := by
  rw [q11EdgeS002G035082E2U_exact]
  exact q11EdgeS002G035082E2AtU_exact

end Li2Lean.P0.Q11Data
end
