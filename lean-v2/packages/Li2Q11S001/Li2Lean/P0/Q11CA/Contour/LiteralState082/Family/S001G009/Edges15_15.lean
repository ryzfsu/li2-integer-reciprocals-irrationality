/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G009.Coordinates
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
def q11EdgeS001G009082E2U : Rat := ((2016488400228163950521 : Rat) / 5007214026496063645000)
def q11EdgeS001G009082E2LogArgument : Rat := ((4255380849994776722822099701117349336171441 : Rat) / 25072192307138922358311448679890686025000000)
def q11EdgeS001G009082E2AtanArgument : Rat := ((2016488400228163950521 : Rat) / 434919971650000000000)
theorem q11EdgeS001G009082E2U_exact : q11EdgeS001G009082X - 2 = q11EdgeS001G009082E2U := by
  have hBridge1 : q11EdgeS001G009082X = N3.frac (12030916453220291240521) (5007214026496063645000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030916453220291240521 : Int) * 1 - (2 : Int) * 5007214026496063645000) * (5007214026496063645000 : Int) = (2016488400228163950521 : Int) * 5007214026496063645000 * 1 := rfl
  have hBridge7 : (q11EdgeS001G009082X - (2 : Rat)) = N3.frac (2016488400228163950521) (5007214026496063645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G009082E2U = N3.frac (2016488400228163950521) (5007214026496063645000) := rfl
  have hInt9 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2016488400228163950521 : Int) * 5007214026496063645000 = (2016488400228163950521 : Int) * 5007214026496063645000 := rfl
  have hBridge12 : (q11EdgeS001G009082X - (2 : Rat)) = q11EdgeS001G009082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G009082E2LogArgument_exact : q11EdgeS001G009082E2U ^ 2 + q11EdgeS001G009082Y ^ 2 = q11EdgeS001G009082E2LogArgument := by
  have hBridge1 : q11EdgeS001G009082E2U = N3.frac (2016488400228163950521) (5007214026496063645000) := rfl
  have hInt2 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2016488400228163950521 : Int) * (2016488400228163950521 : Int) * (25072192307138922358311448679890686025000000 : Int) = (4066225468254739919099599701117349336171441 : Int) * 5007214026496063645000 * 5007214026496063645000 := rfl
  have hBridge6 : (q11EdgeS001G009082E2U * q11EdgeS001G009082E2U) = N3.frac (4066225468254739919099599701117349336171441) (25072192307138922358311448679890686025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082E2U ^ 2) = (q11EdgeS001G009082E2U * q11EdgeS001G009082E2U) := pow_two q11EdgeS001G009082E2U
  have hBridge8 : (q11EdgeS001G009082E2U ^ 2) = N3.frac (4066225468254739919099599701117349336171441) (25072192307138922358311448679890686025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082Y = N3.frac (86983994330000000) (1001442805299212729) := rfl
  have hInt10 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002887692285556894332457947195627441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (86983994330000000 : Int) * (86983994330000000 : Int) * (1002887692285556894332457947195627441 : Int) = (7566215269601472148900000000000000 : Int) * 1001442805299212729 * 1001442805299212729 := rfl
  have hBridge14 : (q11EdgeS001G009082Y * q11EdgeS001G009082Y) = N3.frac (7566215269601472148900000000000000) (1002887692285556894332457947195627441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G009082Y ^ 2) = (q11EdgeS001G009082Y * q11EdgeS001G009082Y) := pow_two q11EdgeS001G009082Y
  have hBridge16 : (q11EdgeS001G009082Y ^ 2) = N3.frac (7566215269601472148900000000000000) (1002887692285556894332457947195627441) := hBridge15.trans hBridge14
  have hInt17 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1002887692285556894332457947195627441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4066225468254739919099599701117349336171441 : Int) * 1002887692285556894332457947195627441 + (7566215269601472148900000000000000 : Int) * 25072192307138922358311448679890686025000000) * (25072192307138922358311448679890686025000000 : Int) = (4255380849994776722822099701117349336171441 : Int) * 25072192307138922358311448679890686025000000 * 1002887692285556894332457947195627441 := rfl
  have hBridge21 : ((q11EdgeS001G009082E2U ^ 2) + (q11EdgeS001G009082Y ^ 2)) = N3.frac (4255380849994776722822099701117349336171441) (25072192307138922358311448679890686025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G009082E2LogArgument = N3.frac (4255380849994776722822099701117349336171441) (25072192307138922358311448679890686025000000) := rfl
  have hInt23 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4255380849994776722822099701117349336171441 : Int) * 25072192307138922358311448679890686025000000 = (4255380849994776722822099701117349336171441 : Int) * 25072192307138922358311448679890686025000000 := rfl
  have hBridge26 : ((q11EdgeS001G009082E2U ^ 2) + (q11EdgeS001G009082Y ^ 2)) = q11EdgeS001G009082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G009082E2AtanArgument_exact : q11EdgeS001G009082E2U / q11EdgeS001G009082Y = q11EdgeS001G009082E2AtanArgument := by
  have hBridge1 : q11EdgeS001G009082E2U = N3.frac (2016488400228163950521) (5007214026496063645000) := rfl
  have hBridge2 : q11EdgeS001G009082Y = N3.frac (86983994330000000) (1001442805299212729) := rfl
  have hInt3 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (86983994330000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2016488400228163950521 : Int) * 1001442805299212729 * (434919971650000000000 : Int) = (2016488400228163950521 : Int) * 5007214026496063645000 * (86983994330000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G009082E2U / q11EdgeS001G009082Y) = N3.frac (2016488400228163950521) (434919971650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G009082E2AtanArgument = N3.frac (2016488400228163950521) (434919971650000000000) := rfl
  have hInt10 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2016488400228163950521 : Int) * 434919971650000000000 = (2016488400228163950521 : Int) * 434919971650000000000 := rfl
  have hBridge13 : (q11EdgeS001G009082E2U / q11EdgeS001G009082Y) = q11EdgeS001G009082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G009082E2LogK : Int := -2
def q11EdgeS001G009082E2LogDown : Rat := ((746458972213 : Rat) / 1099511627776)
def q11EdgeS001G009082E2LogUp : Rat := ((373229486107 : Rat) / 549755813888)
def q11EdgeS001G009082E2LogY : Rat := ((-353052655563 : Rat) / 1845970599989)
theorem q11EdgeS001G009082E2LogK_exact : logRed q11EdgeS001G009082E2LogArgument = q11EdgeS001G009082E2LogK := by
  have hBridge1 : q11EdgeS001G009082E2LogArgument = N3.frac (4255380849994776722822099701117349336171441) (25072192307138922358311448679890686025000000) := rfl
  have hInt2 : (25072192307138922358311448679890686025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10558209784385715806633964876174254444078161 : Int) * 4255380849994776722822099701117349336171441 + (-1791993423483336703828406059541748250557052 : Int) * 25072192307138922358311448679890686025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G009082E2LogArgument.num = (4255380849994776722822099701117349336171441 : Int) ∧ q11EdgeS001G009082E2LogArgument.den = (25072192307138922358311448679890686025000000 : Nat) := N3.canonical hInt2 (10558209784385715806633964876174254444078161) (-1791993423483336703828406059541748250557052) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4255380849994776722822099701117349336171441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4255380849994776722822099701117349336171441 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4255380849994776722822099701117349336171441 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25072192307138922358311448679890686025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25072192307138922358311448679890686025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25072192307138922358311448679890686025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3134024038392365294788931084986335753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4255380849994776722822099701117349336171441 : Int) * 8 * (3134024038392365294788931084986335753125000 : Int) = (4255380849994776722822099701117349336171441 : Int) * 25072192307138922358311448679890686025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G009082E2LogArgument / pow2z (-3 : Int)) = N3.frac (4255380849994776722822099701117349336171441) (3134024038392365294788931084986335753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt41 : 0 < (3134024038392365294788931084986335753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3134024038392365294788931084986335753124999 rfl
  have hInt42 : (4 : Int) * 3134024038392365294788931084986335753125000 < (4255380849994776722822099701117349336171441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 230046396414868989310574763406704996014322 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G009082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (141 : Int) - 144 = -3 := rfl
  have he : (Nat.log2 q11EdgeS001G009082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G009082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4255380849994776722822099701117349336171441 : Int) - (Nat.log2 25072192307138922358311448679890686025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS001G009082E2LogArgument (-3) he hBridge43
theorem q11EdgeS001G009082E2LogDown_exact : rdn (q11EdgeS001G009082E2LogArgument / pow2z q11EdgeS001G009082E2LogK) = q11EdgeS001G009082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS001G009082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G009082E2LogK]
  have hBridge9 : pow2z q11EdgeS001G009082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G009082E2LogArgument = N3.frac (4255380849994776722822099701117349336171441) (25072192307138922358311448679890686025000000) := rfl
  have hInt11 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6268048076784730589577862169972671506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4255380849994776722822099701117349336171441 : Int) * 4 * (6268048076784730589577862169972671506250000 : Int) = (4255380849994776722822099701117349336171441 : Int) * 25072192307138922358311448679890686025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS001G009082E2LogArgument / pow2z q11EdgeS001G009082E2LogK) = N3.frac (4255380849994776722822099701117349336171441) (6268048076784730589577862169972671506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (6268048076784730589577862169972671506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (746458972213 : Int) * 6268048076784730589577862169972671506250000 ≤ (4255380849994776722822099701117349336171441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6174134059409085906125571755048523882295216 rfl
  have hInt19 : (4255380849994776722822099701117349336171441 : Int) * 1099511627776 < ((746458972213 : Int)+1) * 6268048076784730589577862169972671506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93914017375644683452290414924147623954783 rfl
  have hBridge20 : (rdn (q11EdgeS001G009082E2LogArgument / pow2z q11EdgeS001G009082E2LogK)) = N3.frac (746458972213) 1099511627776 := root129_rdn_cert (746458972213 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS001G009082E2LogDown = N3.frac (746458972213) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (746458972213 : Int) * 1099511627776 = (746458972213 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS001G009082E2LogArgument / pow2z q11EdgeS001G009082E2LogK)) = q11EdgeS001G009082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS001G009082E2LogUp_exact : rup (q11EdgeS001G009082E2LogArgument / pow2z q11EdgeS001G009082E2LogK) = q11EdgeS001G009082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS001G009082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G009082E2LogK]
  have hBridge16 : pow2z q11EdgeS001G009082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS001G009082E2LogArgument = N3.frac (4255380849994776722822099701117349336171441) (25072192307138922358311448679890686025000000) := rfl
  have hInt18 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6268048076784730589577862169972671506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4255380849994776722822099701117349336171441 : Int) * 4 * (6268048076784730589577862169972671506250000 : Int) = (4255380849994776722822099701117349336171441 : Int) * 25072192307138922358311448679890686025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G009082E2LogArgument / pow2z q11EdgeS001G009082E2LogK) = N3.frac (4255380849994776722822099701117349336171441) (6268048076784730589577862169972671506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (6268048076784730589577862169972671506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((746458972214 : Int)-1) * 6268048076784730589577862169972671506250000 < (4255380849994776722822099701117349336171441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6174134059409085906125571755048523882295215 rfl
  have hInt26 : (4255380849994776722822099701117349336171441 : Int) * 1099511627776 ≤ (746458972214 : Int) * 6268048076784730589577862169972671506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93914017375644683452290414924147623954784 rfl
  have hBridge27 : (rup (q11EdgeS001G009082E2LogArgument / pow2z q11EdgeS001G009082E2LogK)) = N3.frac (746458972214) 1099511627776 := root129_rup_cert (746458972214 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS001G009082E2LogUp = N3.frac (373229486107) (549755813888) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (746458972214 : Int) * 549755813888 = (373229486107 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS001G009082E2LogArgument / pow2z q11EdgeS001G009082E2LogK)) = q11EdgeS001G009082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS001G009082E2LogY_exact : logCoordinate q11EdgeS001G009082E2LogDown = q11EdgeS001G009082E2LogY := by
  have hBridge1 : q11EdgeS001G009082E2LogDown = N3.frac (746458972213) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((746458972213 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-353052655563 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G009082E2LogDown - (1 : Rat)) = N3.frac (-353052655563) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((746458972213 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1845970599989 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G009082E2LogDown + (1 : Rat)) = N3.frac (1845970599989) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1845970599989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1845970599989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-353052655563 : Int) * 1099511627776 * (1845970599989 : Int) = (-353052655563 : Int) * 1099511627776 * (1845970599989 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G009082E2LogDown - (1 : Rat)) / (q11EdgeS001G009082E2LogDown + (1 : Rat))) = N3.frac (-353052655563) (1845970599989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G009082E2LogDown = ((q11EdgeS001G009082E2LogDown - (1 : Rat)) / (q11EdgeS001G009082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G009082E2LogDown = N3.frac (-353052655563) (1845970599989) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G009082E2LogY = N3.frac (-353052655563) (1845970599989) := rfl
  have hInt23 : (1845970599989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1845970599989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-353052655563 : Int) * 1845970599989 = (-353052655563 : Int) * 1845970599989 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G009082E2LogDown = q11EdgeS001G009082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G009082E2LogH0 : Rat := ((179097580490449859580739617387334082792553607225138998699164552462382914596366930505380538985828096800120085525990013013420332 : Rat) / 176892137031090987080432447134985168914708529197064864762551907221972910746741421814262004231215451075704768455000030198471385)
def q11EdgeS001G009082E2LogH1 : Rat := ((53080892695357196671801776059270206029303667700397748599959839132838148751720961645304831318454591489 : Rat) / 155732847149156641843894002128109476526888887082880921527957692900046207691680000089715719732760507555)
def q11EdgeS001G009082E2LogH2 : Rat := ((3128705771178834490765512871150786560892136725614616656847105260446332511072 : Rat) / 15233840669632898441797194951679205775703839083521707386950199839358296050985)
def q11EdgeS001G009082E2LogH3 : Rat := ((131472362538292650093761323207184338704980414237575 : Rat) / 894107720224845593221567868503847545100764472327357)
def q11EdgeS001G009082E2LogH4 : Rat := ((38605497614662011948424052 : Rat) / 337353138146351116033211979)
def q11EdgeS001G009082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G009082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G009082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G009082E2LogP1 : Rat := ((124646177600086314846969 : Rat) / 3407607456023748646800121)
def q11EdgeS001G009082E2LogP2 : Rat := ((15536669590312259391489637041641607281888486961 : Rat) / 11611788574348644067812569720829188897412525614641)
def q11EdgeS001G009082E2LogP3 : Rat := ((1936586477067922168826980945846299437889924258349169674397361666871209 : Rat) / 39568417323721814134538168705660274742087893723433006199870648933398171561)
def q11EdgeS001G009082E2LogP4 : Rat := ((241388101958533710083995403177594925480586670568915305580094124701274577170291735161867015521 : Rat) / 134833633895373715882159309201826386603367001803360105219010989523849530468987013064688934833558881)
def q11EdgeS001G009082E2LogP5 : Rat := ((30088104227271136039797290148427629297673345054248038015945180433001085588479295582765944676386104557489023862805849 : Rat) / 459460096184651914494629732818143295882359816096272376006628330446682885056471225491589621379780392404427970012987091424601)
def q11EdgeS001G009082E2LogP6 : Rat := ((3750367183162345836282297925943386525977697456536682716713162344520613017885358372992319901072248275033433265296773587330397676107393121681 : Rat) / 1565659649504208572139613670080308092028273712167815615248807297243074269222171089131393240923611424106913133576164345613584387056629729417989176721)
theorem q11EdgeS001G009082E2LogH6_exact : hsum (q11EdgeS001G009082E2LogY ^ 2) 6 0 = q11EdgeS001G009082E2LogH6 := by
  have hBridge1 : q11EdgeS001G009082E2LogY = N3.frac (-353052655563) (1845970599989) := rfl
  have hInt2 : (1845970599989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1845970599989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3407607456023748646800121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-353052655563 : Int) * (-353052655563 : Int) * (3407607456023748646800121 : Int) = (124646177600086314846969 : Int) * 1845970599989 * 1845970599989 := rfl
  have hBridge6 : (q11EdgeS001G009082E2LogY * q11EdgeS001G009082E2LogY) = N3.frac (124646177600086314846969) (3407607456023748646800121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082E2LogY ^ 2) = (q11EdgeS001G009082E2LogY * q11EdgeS001G009082E2LogY) := pow_two q11EdgeS001G009082E2LogY
  have hBridge8 : (q11EdgeS001G009082E2LogY ^ 2) = N3.frac (124646177600086314846969) (3407607456023748646800121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G009082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G009082E2LogH5_exact : hsum (q11EdgeS001G009082E2LogY ^ 2) 5 1 = q11EdgeS001G009082E2LogH5 := by
  have hBridge1 : q11EdgeS001G009082E2LogY = N3.frac (-353052655563) (1845970599989) := rfl
  have hInt2 : (1845970599989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1845970599989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3407607456023748646800121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-353052655563 : Int) * (-353052655563 : Int) * (3407607456023748646800121 : Int) = (124646177600086314846969 : Int) * 1845970599989 * 1845970599989 := rfl
  have hBridge6 : (q11EdgeS001G009082E2LogY * q11EdgeS001G009082E2LogY) = N3.frac (124646177600086314846969) (3407607456023748646800121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082E2LogY ^ 2) = (q11EdgeS001G009082E2LogY * q11EdgeS001G009082E2LogY) := pow_two q11EdgeS001G009082E2LogY
  have hBridge8 : (q11EdgeS001G009082E2LogY ^ 2) = N3.frac (124646177600086314846969) (3407607456023748646800121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3407607456023748646800121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124646177600086314846969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3407607456023748646800121 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G009082E2LogY ^ 2) * q11EdgeS001G009082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G009082E2LogY ^ 2) * q11EdgeS001G009082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G009082E2LogY ^ 2) * q11EdgeS001G009082E2LogH6)) = q11EdgeS001G009082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082E2LogY ^ 2) 5 0 q11EdgeS001G009082E2LogH6 q11EdgeS001G009082E2LogH5 q11EdgeS001G009082E2LogH6_exact hBridge32
theorem q11EdgeS001G009082E2LogH4_exact : hsum (q11EdgeS001G009082E2LogY ^ 2) 4 2 = q11EdgeS001G009082E2LogH4 := by
  have hBridge1 : q11EdgeS001G009082E2LogY = N3.frac (-353052655563) (1845970599989) := rfl
  have hInt2 : (1845970599989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1845970599989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3407607456023748646800121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-353052655563 : Int) * (-353052655563 : Int) * (3407607456023748646800121 : Int) = (124646177600086314846969 : Int) * 1845970599989 * 1845970599989 := rfl
  have hBridge6 : (q11EdgeS001G009082E2LogY * q11EdgeS001G009082E2LogY) = N3.frac (124646177600086314846969) (3407607456023748646800121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082E2LogY ^ 2) = (q11EdgeS001G009082E2LogY * q11EdgeS001G009082E2LogY) := pow_two q11EdgeS001G009082E2LogY
  have hBridge8 : (q11EdgeS001G009082E2LogY ^ 2) = N3.frac (124646177600086314846969) (3407607456023748646800121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082E2LogH4 = N3.frac (38605497614662011948424052) (337353138146351116033211979) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3407607456023748646800121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37483682016261235114801331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124646177600086314846969 : Int) * (1 : Int) * (37483682016261235114801331 : Int) = (124646177600086314846969 : Int) * 3407607456023748646800121 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G009082E2LogY ^ 2) * q11EdgeS001G009082E2LogH5) = N3.frac (124646177600086314846969) (37483682016261235114801331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37483682016261235114801331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (337353138146351116033211979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37483682016261235114801331 + (124646177600086314846969 : Int) * 9) * (337353138146351116033211979 : Int) = (38605497614662011948424052 : Int) * 9 * 37483682016261235114801331 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G009082E2LogY ^ 2) * q11EdgeS001G009082E2LogH5)) = N3.frac (38605497614662011948424052) (337353138146351116033211979) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (337353138146351116033211979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (337353138146351116033211979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38605497614662011948424052 : Int) * 337353138146351116033211979 = (38605497614662011948424052 : Int) * 337353138146351116033211979 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G009082E2LogY ^ 2) * q11EdgeS001G009082E2LogH5)) = q11EdgeS001G009082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082E2LogY ^ 2) 4 1 q11EdgeS001G009082E2LogH5 q11EdgeS001G009082E2LogH4 q11EdgeS001G009082E2LogH5_exact hBridge32
theorem q11EdgeS001G009082E2LogH3_exact : hsum (q11EdgeS001G009082E2LogY ^ 2) 3 3 = q11EdgeS001G009082E2LogH3 := by
  have hBridge1 : q11EdgeS001G009082E2LogY = N3.frac (-353052655563) (1845970599989) := rfl
  have hInt2 : (1845970599989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1845970599989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3407607456023748646800121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-353052655563 : Int) * (-353052655563 : Int) * (3407607456023748646800121 : Int) = (124646177600086314846969 : Int) * 1845970599989 * 1845970599989 := rfl
  have hBridge6 : (q11EdgeS001G009082E2LogY * q11EdgeS001G009082E2LogY) = N3.frac (124646177600086314846969) (3407607456023748646800121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082E2LogY ^ 2) = (q11EdgeS001G009082E2LogY * q11EdgeS001G009082E2LogY) := pow_two q11EdgeS001G009082E2LogY
  have hBridge8 : (q11EdgeS001G009082E2LogY ^ 2) = N3.frac (124646177600086314846969) (3407607456023748646800121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082E2LogH3 = N3.frac (131472362538292650093761323207184338704980414237575) (894107720224845593221567868503847545100764472327357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082E2LogH4 = N3.frac (38605497614662011948424052) (337353138146351116033211979) := rfl
  have hInt19 : (3407607456023748646800121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (337353138146351116033211979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (127729674317835084745938266929121077871537781761051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124646177600086314846969 : Int) * (38605497614662011948424052 : Int) * (127729674317835084745938266929121077871537781761051 : Int) = (534669745779652192546150896866180119063233210932 : Int) * 3407607456023748646800121 * 337353138146351116033211979 := rfl
  have hBridge23 : ((q11EdgeS001G009082E2LogY ^ 2) * q11EdgeS001G009082E2LogH4) = N3.frac (534669745779652192546150896866180119063233210932) (127729674317835084745938266929121077871537781761051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (127729674317835084745938266929121077871537781761051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (894107720224845593221567868503847545100764472327357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 127729674317835084745938266929121077871537781761051 + (534669745779652192546150896866180119063233210932 : Int) * 7) * (894107720224845593221567868503847545100764472327357 : Int) = (131472362538292650093761323207184338704980414237575 : Int) * 7 * 127729674317835084745938266929121077871537781761051 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G009082E2LogY ^ 2) * q11EdgeS001G009082E2LogH4)) = N3.frac (131472362538292650093761323207184338704980414237575) (894107720224845593221567868503847545100764472327357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (894107720224845593221567868503847545100764472327357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (894107720224845593221567868503847545100764472327357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (131472362538292650093761323207184338704980414237575 : Int) * 894107720224845593221567868503847545100764472327357 = (131472362538292650093761323207184338704980414237575 : Int) * 894107720224845593221567868503847545100764472327357 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G009082E2LogY ^ 2) * q11EdgeS001G009082E2LogH4)) = q11EdgeS001G009082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082E2LogY ^ 2) 3 2 q11EdgeS001G009082E2LogH4 q11EdgeS001G009082E2LogH3 q11EdgeS001G009082E2LogH4_exact hBridge32
theorem q11EdgeS001G009082E2LogH2_exact : hsum (q11EdgeS001G009082E2LogY ^ 2) 2 4 = q11EdgeS001G009082E2LogH2 := by
  have hBridge1 : q11EdgeS001G009082E2LogY = N3.frac (-353052655563) (1845970599989) := rfl
  have hInt2 : (1845970599989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1845970599989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3407607456023748646800121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-353052655563 : Int) * (-353052655563 : Int) * (3407607456023748646800121 : Int) = (124646177600086314846969 : Int) * 1845970599989 * 1845970599989 := rfl
  have hBridge6 : (q11EdgeS001G009082E2LogY * q11EdgeS001G009082E2LogY) = N3.frac (124646177600086314846969) (3407607456023748646800121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082E2LogY ^ 2) = (q11EdgeS001G009082E2LogY * q11EdgeS001G009082E2LogY) := pow_two q11EdgeS001G009082E2LogY
  have hBridge8 : (q11EdgeS001G009082E2LogY ^ 2) = N3.frac (124646177600086314846969) (3407607456023748646800121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082E2LogH2 = N3.frac (3128705771178834490765512871150786560892136725614616656847105260446332511072) (15233840669632898441797194951679205775703839083521707386950199839358296050985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082E2LogH3 = N3.frac (131472362538292650093761323207184338704980414237575) (894107720224845593221567868503847545100764472327357) := rfl
  have hInt19 : (3407607456023748646800121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (894107720224845593221567868503847545100764472327357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3046768133926579688359438990335841155140767816704341477390039967871659210197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124646177600086314846969 : Int) * (131472362538292650093761323207184338704980414237575 : Int) * (3046768133926579688359438990335841155140767816704341477390039967871659210197 : Int) = (16387527450450960481214776162989081150273781782055035891413058514934660175 : Int) * 3407607456023748646800121 * 894107720224845593221567868503847545100764472327357 := rfl
  have hBridge23 : ((q11EdgeS001G009082E2LogY ^ 2) * q11EdgeS001G009082E2LogH3) = N3.frac (16387527450450960481214776162989081150273781782055035891413058514934660175) (3046768133926579688359438990335841155140767816704341477390039967871659210197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3046768133926579688359438990335841155140767816704341477390039967871659210197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15233840669632898441797194951679205775703839083521707386950199839358296050985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3046768133926579688359438990335841155140767816704341477390039967871659210197 + (16387527450450960481214776162989081150273781782055035891413058514934660175 : Int) * 5) * (15233840669632898441797194951679205775703839083521707386950199839358296050985 : Int) = (3128705771178834490765512871150786560892136725614616656847105260446332511072 : Int) * 5 * 3046768133926579688359438990335841155140767816704341477390039967871659210197 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G009082E2LogY ^ 2) * q11EdgeS001G009082E2LogH3)) = N3.frac (3128705771178834490765512871150786560892136725614616656847105260446332511072) (15233840669632898441797194951679205775703839083521707386950199839358296050985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15233840669632898441797194951679205775703839083521707386950199839358296050985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15233840669632898441797194951679205775703839083521707386950199839358296050985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3128705771178834490765512871150786560892136725614616656847105260446332511072 : Int) * 15233840669632898441797194951679205775703839083521707386950199839358296050985 = (3128705771178834490765512871150786560892136725614616656847105260446332511072 : Int) * 15233840669632898441797194951679205775703839083521707386950199839358296050985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G009082E2LogY ^ 2) * q11EdgeS001G009082E2LogH3)) = q11EdgeS001G009082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082E2LogY ^ 2) 2 3 q11EdgeS001G009082E2LogH3 q11EdgeS001G009082E2LogH2 q11EdgeS001G009082E2LogH3_exact hBridge32
theorem q11EdgeS001G009082E2LogH1_exact : hsum (q11EdgeS001G009082E2LogY ^ 2) 1 5 = q11EdgeS001G009082E2LogH1 := by
  have hBridge1 : q11EdgeS001G009082E2LogY = N3.frac (-353052655563) (1845970599989) := rfl
  have hInt2 : (1845970599989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1845970599989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3407607456023748646800121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-353052655563 : Int) * (-353052655563 : Int) * (3407607456023748646800121 : Int) = (124646177600086314846969 : Int) * 1845970599989 * 1845970599989 := rfl
  have hBridge6 : (q11EdgeS001G009082E2LogY * q11EdgeS001G009082E2LogY) = N3.frac (124646177600086314846969) (3407607456023748646800121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082E2LogY ^ 2) = (q11EdgeS001G009082E2LogY * q11EdgeS001G009082E2LogY) := pow_two q11EdgeS001G009082E2LogY
  have hBridge8 : (q11EdgeS001G009082E2LogY ^ 2) = N3.frac (124646177600086314846969) (3407607456023748646800121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082E2LogH1 = N3.frac (53080892695357196671801776059270206029303667700397748599959839132838148751720961645304831318454591489) (155732847149156641843894002128109476526888887082880921527957692900046207691680000089715719732760507555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082E2LogH2 = N3.frac (3128705771178834490765512871150786560892136725614616656847105260446332511072) (15233840669632898441797194951679205775703839083521707386950199839358296050985) := rfl
  have hInt19 : (3407607456023748646800121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15233840669632898441797194951679205775703839083521707386950199839358296050985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51910949049718880614631334042703158842296295694293640509319230966682069230560000029905239910920169185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124646177600086314846969 : Int) * (3128705771178834490765512871150786560892136725614616656847105260446332511072 : Int) * (51910949049718880614631334042703158842296295694293640509319230966682069230560000029905239910920169185 : Int) = (389981215212772019056814005522349062335790668701369363546869388718693173720320538466530469178140768 : Int) * 3407607456023748646800121 * 15233840669632898441797194951679205775703839083521707386950199839358296050985 := rfl
  have hBridge23 : ((q11EdgeS001G009082E2LogY ^ 2) * q11EdgeS001G009082E2LogH2) = N3.frac (389981215212772019056814005522349062335790668701369363546869388718693173720320538466530469178140768) (51910949049718880614631334042703158842296295694293640509319230966682069230560000029905239910920169185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51910949049718880614631334042703158842296295694293640509319230966682069230560000029905239910920169185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (155732847149156641843894002128109476526888887082880921527957692900046207691680000089715719732760507555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 51910949049718880614631334042703158842296295694293640509319230966682069230560000029905239910920169185 + (389981215212772019056814005522349062335790668701369363546869388718693173720320538466530469178140768 : Int) * 3) * (155732847149156641843894002128109476526888887082880921527957692900046207691680000089715719732760507555 : Int) = (53080892695357196671801776059270206029303667700397748599959839132838148751720961645304831318454591489 : Int) * 3 * 51910949049718880614631334042703158842296295694293640509319230966682069230560000029905239910920169185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G009082E2LogY ^ 2) * q11EdgeS001G009082E2LogH2)) = N3.frac (53080892695357196671801776059270206029303667700397748599959839132838148751720961645304831318454591489) (155732847149156641843894002128109476526888887082880921527957692900046207691680000089715719732760507555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (155732847149156641843894002128109476526888887082880921527957692900046207691680000089715719732760507555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (155732847149156641843894002128109476526888887082880921527957692900046207691680000089715719732760507555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53080892695357196671801776059270206029303667700397748599959839132838148751720961645304831318454591489 : Int) * 155732847149156641843894002128109476526888887082880921527957692900046207691680000089715719732760507555 = (53080892695357196671801776059270206029303667700397748599959839132838148751720961645304831318454591489 : Int) * 155732847149156641843894002128109476526888887082880921527957692900046207691680000089715719732760507555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G009082E2LogY ^ 2) * q11EdgeS001G009082E2LogH2)) = q11EdgeS001G009082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082E2LogY ^ 2) 1 4 q11EdgeS001G009082E2LogH2 q11EdgeS001G009082E2LogH1 q11EdgeS001G009082E2LogH2_exact hBridge32
theorem q11EdgeS001G009082E2LogH0_exact : hsum (q11EdgeS001G009082E2LogY ^ 2) 0 6 = q11EdgeS001G009082E2LogH0 := by
  have hBridge1 : q11EdgeS001G009082E2LogY = N3.frac (-353052655563) (1845970599989) := rfl
  have hInt2 : (1845970599989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1845970599989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3407607456023748646800121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-353052655563 : Int) * (-353052655563 : Int) * (3407607456023748646800121 : Int) = (124646177600086314846969 : Int) * 1845970599989 * 1845970599989 := rfl
  have hBridge6 : (q11EdgeS001G009082E2LogY * q11EdgeS001G009082E2LogY) = N3.frac (124646177600086314846969) (3407607456023748646800121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082E2LogY ^ 2) = (q11EdgeS001G009082E2LogY * q11EdgeS001G009082E2LogY) := pow_two q11EdgeS001G009082E2LogY
  have hBridge8 : (q11EdgeS001G009082E2LogY ^ 2) = N3.frac (124646177600086314846969) (3407607456023748646800121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082E2LogH0 = N3.frac (179097580490449859580739617387334082792553607225138998699164552462382914596366930505380538985828096800120085525990013013420332) (176892137031090987080432447134985168914708529197064864762551907221972910746741421814262004231215451075704768455000030198471385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082E2LogH1 = N3.frac (53080892695357196671801776059270206029303667700397748599959839132838148751720961645304831318454591489) (155732847149156641843894002128109476526888887082880921527957692900046207691680000089715719732760507555) := rfl
  have hInt19 : (3407607456023748646800121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (155732847149156641843894002128109476526888887082880921527957692900046207691680000089715719732760507555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (176892137031090987080432447134985168914708529197064864762551907221972910746741421814262004231215451075704768455000030198471385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124646177600086314846969 : Int) * (53080892695357196671801776059270206029303667700397748599959839132838148751720961645304831318454591489 : Int) * (176892137031090987080432447134985168914708529197064864762551907221972910746741421814262004231215451075704768455000030198471385 : Int) = (2205443459358872500307170252348913877845078028074133936612645240410003849625508691118534754612645724415317070989982814948947 : Int) * 3407607456023748646800121 * 155732847149156641843894002128109476526888887082880921527957692900046207691680000089715719732760507555 := rfl
  have hBridge23 : ((q11EdgeS001G009082E2LogY ^ 2) * q11EdgeS001G009082E2LogH1) = N3.frac (2205443459358872500307170252348913877845078028074133936612645240410003849625508691118534754612645724415317070989982814948947) (176892137031090987080432447134985168914708529197064864762551907221972910746741421814262004231215451075704768455000030198471385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (176892137031090987080432447134985168914708529197064864762551907221972910746741421814262004231215451075704768455000030198471385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (176892137031090987080432447134985168914708529197064864762551907221972910746741421814262004231215451075704768455000030198471385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 176892137031090987080432447134985168914708529197064864762551907221972910746741421814262004231215451075704768455000030198471385 + (2205443459358872500307170252348913877845078028074133936612645240410003849625508691118534754612645724415317070989982814948947 : Int) * 1) * (176892137031090987080432447134985168914708529197064864762551907221972910746741421814262004231215451075704768455000030198471385 : Int) = (179097580490449859580739617387334082792553607225138998699164552462382914596366930505380538985828096800120085525990013013420332 : Int) * 1 * 176892137031090987080432447134985168914708529197064864762551907221972910746741421814262004231215451075704768455000030198471385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G009082E2LogY ^ 2) * q11EdgeS001G009082E2LogH1)) = N3.frac (179097580490449859580739617387334082792553607225138998699164552462382914596366930505380538985828096800120085525990013013420332) (176892137031090987080432447134985168914708529197064864762551907221972910746741421814262004231215451075704768455000030198471385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (176892137031090987080432447134985168914708529197064864762551907221972910746741421814262004231215451075704768455000030198471385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (176892137031090987080432447134985168914708529197064864762551907221972910746741421814262004231215451075704768455000030198471385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (179097580490449859580739617387334082792553607225138998699164552462382914596366930505380538985828096800120085525990013013420332 : Int) * 176892137031090987080432447134985168914708529197064864762551907221972910746741421814262004231215451075704768455000030198471385 = (179097580490449859580739617387334082792553607225138998699164552462382914596366930505380538985828096800120085525990013013420332 : Int) * 176892137031090987080432447134985168914708529197064864762551907221972910746741421814262004231215451075704768455000030198471385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G009082E2LogY ^ 2) * q11EdgeS001G009082E2LogH1)) = q11EdgeS001G009082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082E2LogY ^ 2) 0 5 q11EdgeS001G009082E2LogH1 q11EdgeS001G009082E2LogH0 q11EdgeS001G009082E2LogH1_exact hBridge32
theorem q11EdgeS001G009082E2LogP0_exact : (q11EdgeS001G009082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G009082E2LogP0 := by
  have hBridge1 : q11EdgeS001G009082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G009082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G009082E2LogP1_exact : (q11EdgeS001G009082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G009082E2LogP1 := by
  have hBridge1 : q11EdgeS001G009082E2LogP1 = N3.frac (124646177600086314846969) (3407607456023748646800121) := rfl
  have hBridge2 : q11EdgeS001G009082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G009082E2LogY = N3.frac (-353052655563) (1845970599989) := rfl
  have hInt4 : (1845970599989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1845970599989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3407607456023748646800121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-353052655563 : Int) * (-353052655563 : Int) * (3407607456023748646800121 : Int) = (124646177600086314846969 : Int) * 1845970599989 * 1845970599989 := rfl
  have hBridge8 : (q11EdgeS001G009082E2LogY * q11EdgeS001G009082E2LogY) = N3.frac (124646177600086314846969) (3407607456023748646800121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082E2LogY ^ 2) = (q11EdgeS001G009082E2LogY * q11EdgeS001G009082E2LogY) := pow_two q11EdgeS001G009082E2LogY
  have hBridge10 : (q11EdgeS001G009082E2LogY ^ 2) = N3.frac (124646177600086314846969) (3407607456023748646800121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3407607456023748646800121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3407607456023748646800121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (124646177600086314846969 : Int) * (3407607456023748646800121 : Int) = (124646177600086314846969 : Int) * 1 * 3407607456023748646800121 := rfl
  have hBridge15 : (q11EdgeS001G009082E2LogP0 * (q11EdgeS001G009082E2LogY ^ 2)) = N3.frac (124646177600086314846969) (3407607456023748646800121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3407607456023748646800121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3407607456023748646800121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (124646177600086314846969 : Int) * 3407607456023748646800121 = (124646177600086314846969 : Int) * 3407607456023748646800121 := rfl
  have hBridge19 : (q11EdgeS001G009082E2LogP0 * (q11EdgeS001G009082E2LogY ^ 2)) = q11EdgeS001G009082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082E2LogY ^ 2) 0 q11EdgeS001G009082E2LogP0 q11EdgeS001G009082E2LogP1 q11EdgeS001G009082E2LogP0_exact hBridge19
theorem q11EdgeS001G009082E2LogP2_exact : (q11EdgeS001G009082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G009082E2LogP2 := by
  have hBridge1 : q11EdgeS001G009082E2LogP2 = N3.frac (15536669590312259391489637041641607281888486961) (11611788574348644067812569720829188897412525614641) := rfl
  have hBridge2 : q11EdgeS001G009082E2LogP1 = N3.frac (124646177600086314846969) (3407607456023748646800121) := rfl
  have hBridge3 : q11EdgeS001G009082E2LogY = N3.frac (-353052655563) (1845970599989) := rfl
  have hInt4 : (1845970599989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1845970599989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3407607456023748646800121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-353052655563 : Int) * (-353052655563 : Int) * (3407607456023748646800121 : Int) = (124646177600086314846969 : Int) * 1845970599989 * 1845970599989 := rfl
  have hBridge8 : (q11EdgeS001G009082E2LogY * q11EdgeS001G009082E2LogY) = N3.frac (124646177600086314846969) (3407607456023748646800121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082E2LogY ^ 2) = (q11EdgeS001G009082E2LogY * q11EdgeS001G009082E2LogY) := pow_two q11EdgeS001G009082E2LogY
  have hBridge10 : (q11EdgeS001G009082E2LogY ^ 2) = N3.frac (124646177600086314846969) (3407607456023748646800121) := hBridge9.trans hBridge8
  have hInt11 : (3407607456023748646800121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3407607456023748646800121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11611788574348644067812569720829188897412525614641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (124646177600086314846969 : Int) * (124646177600086314846969 : Int) * (11611788574348644067812569720829188897412525614641 : Int) = (15536669590312259391489637041641607281888486961 : Int) * 3407607456023748646800121 * 3407607456023748646800121 := rfl
  have hBridge15 : (q11EdgeS001G009082E2LogP1 * (q11EdgeS001G009082E2LogY ^ 2)) = N3.frac (15536669590312259391489637041641607281888486961) (11611788574348644067812569720829188897412525614641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11611788574348644067812569720829188897412525614641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11611788574348644067812569720829188897412525614641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15536669590312259391489637041641607281888486961 : Int) * 11611788574348644067812569720829188897412525614641 = (15536669590312259391489637041641607281888486961 : Int) * 11611788574348644067812569720829188897412525614641 := rfl
  have hBridge19 : (q11EdgeS001G009082E2LogP1 * (q11EdgeS001G009082E2LogY ^ 2)) = q11EdgeS001G009082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082E2LogY ^ 2) 1 q11EdgeS001G009082E2LogP1 q11EdgeS001G009082E2LogP2 q11EdgeS001G009082E2LogP1_exact hBridge19
theorem q11EdgeS001G009082E2LogP3_exact : (q11EdgeS001G009082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G009082E2LogP3 := by
  have hBridge1 : q11EdgeS001G009082E2LogP3 = N3.frac (1936586477067922168826980945846299437889924258349169674397361666871209) (39568417323721814134538168705660274742087893723433006199870648933398171561) := rfl
  have hBridge2 : q11EdgeS001G009082E2LogP2 = N3.frac (15536669590312259391489637041641607281888486961) (11611788574348644067812569720829188897412525614641) := rfl
  have hBridge3 : q11EdgeS001G009082E2LogY = N3.frac (-353052655563) (1845970599989) := rfl
  have hInt4 : (1845970599989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1845970599989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3407607456023748646800121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-353052655563 : Int) * (-353052655563 : Int) * (3407607456023748646800121 : Int) = (124646177600086314846969 : Int) * 1845970599989 * 1845970599989 := rfl
  have hBridge8 : (q11EdgeS001G009082E2LogY * q11EdgeS001G009082E2LogY) = N3.frac (124646177600086314846969) (3407607456023748646800121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082E2LogY ^ 2) = (q11EdgeS001G009082E2LogY * q11EdgeS001G009082E2LogY) := pow_two q11EdgeS001G009082E2LogY
  have hBridge10 : (q11EdgeS001G009082E2LogY ^ 2) = N3.frac (124646177600086314846969) (3407607456023748646800121) := hBridge9.trans hBridge8
  have hInt11 : (11611788574348644067812569720829188897412525614641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3407607456023748646800121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (39568417323721814134538168705660274742087893723433006199870648933398171561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15536669590312259391489637041641607281888486961 : Int) * (124646177600086314846969 : Int) * (39568417323721814134538168705660274742087893723433006199870648933398171561 : Int) = (1936586477067922168826980945846299437889924258349169674397361666871209 : Int) * 11611788574348644067812569720829188897412525614641 * 3407607456023748646800121 := rfl
  have hBridge15 : (q11EdgeS001G009082E2LogP2 * (q11EdgeS001G009082E2LogY ^ 2)) = N3.frac (1936586477067922168826980945846299437889924258349169674397361666871209) (39568417323721814134538168705660274742087893723433006199870648933398171561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (39568417323721814134538168705660274742087893723433006199870648933398171561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (39568417323721814134538168705660274742087893723433006199870648933398171561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1936586477067922168826980945846299437889924258349169674397361666871209 : Int) * 39568417323721814134538168705660274742087893723433006199870648933398171561 = (1936586477067922168826980945846299437889924258349169674397361666871209 : Int) * 39568417323721814134538168705660274742087893723433006199870648933398171561 := rfl
  have hBridge19 : (q11EdgeS001G009082E2LogP2 * (q11EdgeS001G009082E2LogY ^ 2)) = q11EdgeS001G009082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082E2LogY ^ 2) 2 q11EdgeS001G009082E2LogP2 q11EdgeS001G009082E2LogP3 q11EdgeS001G009082E2LogP2_exact hBridge19
theorem q11EdgeS001G009082E2LogP4_exact : (q11EdgeS001G009082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G009082E2LogP4 := by
  have hBridge1 : q11EdgeS001G009082E2LogP4 = N3.frac (241388101958533710083995403177594925480586670568915305580094124701274577170291735161867015521) (134833633895373715882159309201826386603367001803360105219010989523849530468987013064688934833558881) := rfl
  have hBridge2 : q11EdgeS001G009082E2LogP3 = N3.frac (1936586477067922168826980945846299437889924258349169674397361666871209) (39568417323721814134538168705660274742087893723433006199870648933398171561) := rfl
  have hBridge3 : q11EdgeS001G009082E2LogY = N3.frac (-353052655563) (1845970599989) := rfl
  have hInt4 : (1845970599989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1845970599989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3407607456023748646800121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-353052655563 : Int) * (-353052655563 : Int) * (3407607456023748646800121 : Int) = (124646177600086314846969 : Int) * 1845970599989 * 1845970599989 := rfl
  have hBridge8 : (q11EdgeS001G009082E2LogY * q11EdgeS001G009082E2LogY) = N3.frac (124646177600086314846969) (3407607456023748646800121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082E2LogY ^ 2) = (q11EdgeS001G009082E2LogY * q11EdgeS001G009082E2LogY) := pow_two q11EdgeS001G009082E2LogY
  have hBridge10 : (q11EdgeS001G009082E2LogY ^ 2) = N3.frac (124646177600086314846969) (3407607456023748646800121) := hBridge9.trans hBridge8
  have hInt11 : (39568417323721814134538168705660274742087893723433006199870648933398171561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3407607456023748646800121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (134833633895373715882159309201826386603367001803360105219010989523849530468987013064688934833558881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1936586477067922168826980945846299437889924258349169674397361666871209 : Int) * (124646177600086314846969 : Int) * (134833633895373715882159309201826386603367001803360105219010989523849530468987013064688934833558881 : Int) = (241388101958533710083995403177594925480586670568915305580094124701274577170291735161867015521 : Int) * 39568417323721814134538168705660274742087893723433006199870648933398171561 * 3407607456023748646800121 := rfl
  have hBridge15 : (q11EdgeS001G009082E2LogP3 * (q11EdgeS001G009082E2LogY ^ 2)) = N3.frac (241388101958533710083995403177594925480586670568915305580094124701274577170291735161867015521) (134833633895373715882159309201826386603367001803360105219010989523849530468987013064688934833558881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (134833633895373715882159309201826386603367001803360105219010989523849530468987013064688934833558881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (134833633895373715882159309201826386603367001803360105219010989523849530468987013064688934833558881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (241388101958533710083995403177594925480586670568915305580094124701274577170291735161867015521 : Int) * 134833633895373715882159309201826386603367001803360105219010989523849530468987013064688934833558881 = (241388101958533710083995403177594925480586670568915305580094124701274577170291735161867015521 : Int) * 134833633895373715882159309201826386603367001803360105219010989523849530468987013064688934833558881 := rfl
  have hBridge19 : (q11EdgeS001G009082E2LogP3 * (q11EdgeS001G009082E2LogY ^ 2)) = q11EdgeS001G009082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082E2LogY ^ 2) 3 q11EdgeS001G009082E2LogP3 q11EdgeS001G009082E2LogP4 q11EdgeS001G009082E2LogP3_exact hBridge19
theorem q11EdgeS001G009082E2LogP5_exact : (q11EdgeS001G009082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G009082E2LogP5 := by
  have hBridge1 : q11EdgeS001G009082E2LogP5 = N3.frac (30088104227271136039797290148427629297673345054248038015945180433001085588479295582765944676386104557489023862805849) (459460096184651914494629732818143295882359816096272376006628330446682885056471225491589621379780392404427970012987091424601) := rfl
  have hBridge2 : q11EdgeS001G009082E2LogP4 = N3.frac (241388101958533710083995403177594925480586670568915305580094124701274577170291735161867015521) (134833633895373715882159309201826386603367001803360105219010989523849530468987013064688934833558881) := rfl
  have hBridge3 : q11EdgeS001G009082E2LogY = N3.frac (-353052655563) (1845970599989) := rfl
  have hInt4 : (1845970599989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1845970599989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3407607456023748646800121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-353052655563 : Int) * (-353052655563 : Int) * (3407607456023748646800121 : Int) = (124646177600086314846969 : Int) * 1845970599989 * 1845970599989 := rfl
  have hBridge8 : (q11EdgeS001G009082E2LogY * q11EdgeS001G009082E2LogY) = N3.frac (124646177600086314846969) (3407607456023748646800121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082E2LogY ^ 2) = (q11EdgeS001G009082E2LogY * q11EdgeS001G009082E2LogY) := pow_two q11EdgeS001G009082E2LogY
  have hBridge10 : (q11EdgeS001G009082E2LogY ^ 2) = N3.frac (124646177600086314846969) (3407607456023748646800121) := hBridge9.trans hBridge8
  have hInt11 : (134833633895373715882159309201826386603367001803360105219010989523849530468987013064688934833558881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3407607456023748646800121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (459460096184651914494629732818143295882359816096272376006628330446682885056471225491589621379780392404427970012987091424601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (241388101958533710083995403177594925480586670568915305580094124701274577170291735161867015521 : Int) * (124646177600086314846969 : Int) * (459460096184651914494629732818143295882359816096272376006628330446682885056471225491589621379780392404427970012987091424601 : Int) = (30088104227271136039797290148427629297673345054248038015945180433001085588479295582765944676386104557489023862805849 : Int) * 134833633895373715882159309201826386603367001803360105219010989523849530468987013064688934833558881 * 3407607456023748646800121 := rfl
  have hBridge15 : (q11EdgeS001G009082E2LogP4 * (q11EdgeS001G009082E2LogY ^ 2)) = N3.frac (30088104227271136039797290148427629297673345054248038015945180433001085588479295582765944676386104557489023862805849) (459460096184651914494629732818143295882359816096272376006628330446682885056471225491589621379780392404427970012987091424601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (459460096184651914494629732818143295882359816096272376006628330446682885056471225491589621379780392404427970012987091424601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (459460096184651914494629732818143295882359816096272376006628330446682885056471225491589621379780392404427970012987091424601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30088104227271136039797290148427629297673345054248038015945180433001085588479295582765944676386104557489023862805849 : Int) * 459460096184651914494629732818143295882359816096272376006628330446682885056471225491589621379780392404427970012987091424601 = (30088104227271136039797290148427629297673345054248038015945180433001085588479295582765944676386104557489023862805849 : Int) * 459460096184651914494629732818143295882359816096272376006628330446682885056471225491589621379780392404427970012987091424601 := rfl
  have hBridge19 : (q11EdgeS001G009082E2LogP4 * (q11EdgeS001G009082E2LogY ^ 2)) = q11EdgeS001G009082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082E2LogY ^ 2) 4 q11EdgeS001G009082E2LogP4 q11EdgeS001G009082E2LogP5 q11EdgeS001G009082E2LogP4_exact hBridge19
theorem q11EdgeS001G009082E2LogP6_exact : (q11EdgeS001G009082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G009082E2LogP6 := by
  have hBridge1 : q11EdgeS001G009082E2LogP6 = N3.frac (3750367183162345836282297925943386525977697456536682716713162344520613017885358372992319901072248275033433265296773587330397676107393121681) (1565659649504208572139613670080308092028273712167815615248807297243074269222171089131393240923611424106913133576164345613584387056629729417989176721) := rfl
  have hBridge2 : q11EdgeS001G009082E2LogP5 = N3.frac (30088104227271136039797290148427629297673345054248038015945180433001085588479295582765944676386104557489023862805849) (459460096184651914494629732818143295882359816096272376006628330446682885056471225491589621379780392404427970012987091424601) := rfl
  have hBridge3 : q11EdgeS001G009082E2LogY = N3.frac (-353052655563) (1845970599989) := rfl
  have hInt4 : (1845970599989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1845970599989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3407607456023748646800121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-353052655563 : Int) * (-353052655563 : Int) * (3407607456023748646800121 : Int) = (124646177600086314846969 : Int) * 1845970599989 * 1845970599989 := rfl
  have hBridge8 : (q11EdgeS001G009082E2LogY * q11EdgeS001G009082E2LogY) = N3.frac (124646177600086314846969) (3407607456023748646800121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082E2LogY ^ 2) = (q11EdgeS001G009082E2LogY * q11EdgeS001G009082E2LogY) := pow_two q11EdgeS001G009082E2LogY
  have hBridge10 : (q11EdgeS001G009082E2LogY ^ 2) = N3.frac (124646177600086314846969) (3407607456023748646800121) := hBridge9.trans hBridge8
  have hInt11 : (459460096184651914494629732818143295882359816096272376006628330446682885056471225491589621379780392404427970012987091424601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3407607456023748646800121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1565659649504208572139613670080308092028273712167815615248807297243074269222171089131393240923611424106913133576164345613584387056629729417989176721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30088104227271136039797290148427629297673345054248038015945180433001085588479295582765944676386104557489023862805849 : Int) * (124646177600086314846969 : Int) * (1565659649504208572139613670080308092028273712167815615248807297243074269222171089131393240923611424106913133576164345613584387056629729417989176721 : Int) = (3750367183162345836282297925943386525977697456536682716713162344520613017885358372992319901072248275033433265296773587330397676107393121681 : Int) * 459460096184651914494629732818143295882359816096272376006628330446682885056471225491589621379780392404427970012987091424601 * 3407607456023748646800121 := rfl
  have hBridge15 : (q11EdgeS001G009082E2LogP5 * (q11EdgeS001G009082E2LogY ^ 2)) = N3.frac (3750367183162345836282297925943386525977697456536682716713162344520613017885358372992319901072248275033433265296773587330397676107393121681) (1565659649504208572139613670080308092028273712167815615248807297243074269222171089131393240923611424106913133576164345613584387056629729417989176721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1565659649504208572139613670080308092028273712167815615248807297243074269222171089131393240923611424106913133576164345613584387056629729417989176721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1565659649504208572139613670080308092028273712167815615248807297243074269222171089131393240923611424106913133576164345613584387056629729417989176721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3750367183162345836282297925943386525977697456536682716713162344520613017885358372992319901072248275033433265296773587330397676107393121681 : Int) * 1565659649504208572139613670080308092028273712167815615248807297243074269222171089131393240923611424106913133576164345613584387056629729417989176721 = (3750367183162345836282297925943386525977697456536682716713162344520613017885358372992319901072248275033433265296773587330397676107393121681 : Int) * 1565659649504208572139613670080308092028273712167815615248807297243074269222171089131393240923611424106913133576164345613584387056629729417989176721 := rfl
  have hBridge19 : (q11EdgeS001G009082E2LogP5 * (q11EdgeS001G009082E2LogY ^ 2)) = q11EdgeS001G009082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082E2LogY ^ 2) 5 q11EdgeS001G009082E2LogP5 q11EdgeS001G009082E2LogP6 q11EdgeS001G009082E2LogP5_exact hBridge19
def q11EdgeS001G009082E2LogPositive : QI := ⟨((-243758304573 : Rat) / 137438953472), ((-975033217245 : Rat) / 549755813888)⟩
theorem q11EdgeS001G009082E2LogPositive_exact : logPos q11EdgeS001G009082E2LogArgument q11EdgeS001G009082E2LogK = q11EdgeS001G009082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G009082E2LogArgument q11EdgeS001G009082E2LogK q11EdgeS001G009082E2LogDown q11EdgeS001G009082E2LogUp q11EdgeS001G009082E2LogY q11EdgeS001G009082E2LogH0 q11EdgeS001G009082E2LogP6 q11EdgeS001G009082E2LogPositive
    q11EdgeS001G009082E2LogDown_exact q11EdgeS001G009082E2LogUp_exact q11EdgeS001G009082E2LogY_exact q11EdgeS001G009082E2LogH0_exact q11EdgeS001G009082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082E2LogDown = N3.frac (746458972213) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G009082E2LogUp = N3.frac (373229486107) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G009082E2LogY = N3.frac (-353052655563) (1845970599989) := rfl
  have hBridge7 : q11EdgeS001G009082E2LogH0 = N3.frac (179097580490449859580739617387334082792553607225138998699164552462382914596366930505380538985828096800120085525990013013420332) (176892137031090987080432447134985168914708529197064864762551907221972910746741421814262004231215451075704768455000030198471385) := rfl
  have hBridge8 : q11EdgeS001G009082E2LogP6 = N3.frac (3750367183162345836282297925943386525977697456536682716713162344520613017885358372992319901072248275033433265296773587330397676107393121681) (1565659649504208572139613670080308092028273712167815615248807297243074269222171089131393240923611424106913133576164345613584387056629729417989176721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (746458972213 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 746458972212 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G009082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1845970599989 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1845970599988 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-353052655563 : Int) * 1 < (0 : Int) * 1845970599989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 353052655562 rfl
  have hBridge16 : q11EdgeS001G009082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G009082E2LogY) = N3.frac (353052655563) (1845970599989) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-353052655563) (1845970599989))
  have hInt18 : (1845970599989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (176892137031090987080432447134985168914708529197064864762551907221972910746741421814262004231215451075704768455000030198471385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (326537684328619434568116131839352096334101015608961552823479088193301596255467008453112164867942442904946006885904726292485341319097814765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-353052655563 : Int) * (179097580490449859580739617387334082792553607225138998699164552462382914596366930505380538985828096800120085525990013013420332 : Int) * (326537684328619434568116131839352096334101015608961552823479088193301596255467008453112164867942442904946006885904726292485341319097814765 : Int) = (-63230876397061462885480579726238865890969953872870187102534847796360718661207179086879672948806860397900619012245453749004976170137106916 : Int) * 1845970599989 * 176892137031090987080432447134985168914708529197064864762551907221972910746741421814262004231215451075704768455000030198471385 := rfl
  have hBridge22 : (q11EdgeS001G009082E2LogY * q11EdgeS001G009082E2LogH0) = N3.frac (-63230876397061462885480579726238865890969953872870187102534847796360718661207179086879672948806860397900619012245453749004976170137106916) (326537684328619434568116131839352096334101015608961552823479088193301596255467008453112164867942442904946006885904726292485341319097814765) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (326537684328619434568116131839352096334101015608961552823479088193301596255467008453112164867942442904946006885904726292485341319097814765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (326537684328619434568116131839352096334101015608961552823479088193301596255467008453112164867942442904946006885904726292485341319097814765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-63230876397061462885480579726238865890969953872870187102534847796360718661207179086879672948806860397900619012245453749004976170137106916 : Int) * (326537684328619434568116131839352096334101015608961552823479088193301596255467008453112164867942442904946006885904726292485341319097814765 : Int) = (-126461752794122925770961159452477731781939907745740374205069695592721437322414358173759345897613720795801238024490907498009952340274213832 : Int) * 1 * 326537684328619434568116131839352096334101015608961552823479088193301596255467008453112164867942442904946006885904726292485341319097814765 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G009082E2LogY * q11EdgeS001G009082E2LogH0)) = N3.frac (-126461752794122925770961159452477731781939907745740374205069695592721437322414358173759345897613720795801238024490907498009952340274213832) (326537684328619434568116131839352096334101015608961552823479088193301596255467008453112164867942442904946006885904726292485341319097814765) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1845970599989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1565659649504208572139613670080308092028273712167815615248807297243074269222171089131393240923611424106913133576164345613584387056629729417989176721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2890161682573851344293159636032812626455404252402338881136363984008439274330938881745087577803258209075333175670296198301577931323809587333940204321572521656069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (353052655563 : Int) * (3750367183162345836282297925943386525977697456536682716713162344520613017885358372992319901072248275033433265296773587330397676107393121681 : Int) * (2890161682573851344293159636032812626455404252402338881136363984008439274330938881745087577803258209075333175670296198301577931323809587333940204321572521656069 : Int) = (1324077093351794217648061318082239724993779171942466606058347208688537528157093388280875599677570704623399606922168206302954791422559098386677440561403 : Int) * 1845970599989 * 1565659649504208572139613670080308092028273712167815615248807297243074269222171089131393240923611424106913133576164345613584387056629729417989176721 := rfl
  have hBridge32 : ((-q11EdgeS001G009082E2LogY) * q11EdgeS001G009082E2LogP6) = N3.frac (1324077093351794217648061318082239724993779171942466606058347208688537528157093388280875599677570704623399606922168206302954791422559098386677440561403) (2890161682573851344293159636032812626455404252402338881136363984008439274330938881745087577803258209075333175670296198301577931323809587333940204321572521656069) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1845970599989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1845970599989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3407607456023748646800121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-353052655563 : Int) * (-353052655563 : Int) * (3407607456023748646800121 : Int) = (124646177600086314846969 : Int) * 1845970599989 * 1845970599989 := rfl
  have hBridge37 : (q11EdgeS001G009082E2LogY * q11EdgeS001G009082E2LogY) = N3.frac (124646177600086314846969) (3407607456023748646800121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G009082E2LogY ^ 2) = (q11EdgeS001G009082E2LogY * q11EdgeS001G009082E2LogY) := pow_two q11EdgeS001G009082E2LogY
  have hBridge39 : (q11EdgeS001G009082E2LogY ^ 2) = N3.frac (124646177600086314846969) (3407607456023748646800121) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3407607456023748646800121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3407607456023748646800121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3407607456023748646800121 - (124646177600086314846969 : Int) * 1) * (3407607456023748646800121 : Int) = (3282961278423662331953152 : Int) * 1 * 3407607456023748646800121 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G009082E2LogY ^ 2)) = N3.frac (3282961278423662331953152) (3407607456023748646800121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2890161682573851344293159636032812626455404252402338881136363984008439274330938881745087577803258209075333175670296198301577931323809587333940204321572521656069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3407607456023748646800121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2784443048303861682334091015038852412634315945824099449604245462258815126007328460476103229145818487280969205169609071328772523827316251765262994128121655984128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3282961278423662331953152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1324077093351794217648061318082239724993779171942466606058347208688537528157093388280875599677570704623399606922168206302954791422559098386677440561403 : Int) * 3407607456023748646800121 * (2784443048303861682334091015038852412634315945824099449604245462258815126007328460476103229145818487280969205169609071328772523827316251765262994128121655984128 : Int) = (1324077093351794217648061318082239724993779171942466606058347208688537528157093388280875599677570704623399606922168206302954791422559098386677440561403 : Int) * 2890161682573851344293159636032812626455404252402338881136363984008439274330938881745087577803258209075333175670296198301577931323809587333940204321572521656069 * (3282961278423662331953152 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G009082E2LogY) * q11EdgeS001G009082E2LogP6) / ((1 : Rat) - (q11EdgeS001G009082E2LogY ^ 2))) = N3.frac (1324077093351794217648061318082239724993779171942466606058347208688537528157093388280875599677570704623399606922168206302954791422559098386677440561403) (2784443048303861682334091015038852412634315945824099449604245462258815126007328460476103229145818487280969205169609071328772523827316251765262994128121655984128) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2784443048303861682334091015038852412634315945824099449604245462258815126007328460476103229145818487280969205169609071328772523827316251765262994128121655984128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1392221524151930841167045507519426206317157972912049724802122731129407563003664230238051614572909243640484602584804535664386261913658125882631497064060827992064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1324077093351794217648061318082239724993779171942466606058347208688537528157093388280875599677570704623399606922168206302954791422559098386677440561403 : Int) * (1392221524151930841167045507519426206317157972912049724802122731129407563003664230238051614572909243640484602584804535664386261913658125882631497064060827992064 : Int) = (1324077093351794217648061318082239724993779171942466606058347208688537528157093388280875599677570704623399606922168206302954791422559098386677440561403 : Int) * 1 * 2784443048303861682334091015038852412634315945824099449604245462258815126007328460476103229145818487280969205169609071328772523827316251765262994128121655984128 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G009082E2LogY) * q11EdgeS001G009082E2LogP6) / ((1 : Rat) - (q11EdgeS001G009082E2LogY ^ 2)))) = N3.frac (1324077093351794217648061318082239724993779171942466606058347208688537528157093388280875599677570704623399606922168206302954791422559098386677440561403) (1392221524151930841167045507519426206317157972912049724802122731129407563003664230238051614572909243640484602584804535664386261913658125882631497064060827992064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS001G009082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS001G009082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS001G009082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS001G009082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((373229486107 : Int) * 1099511627776 - (746458972213 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G009082E2LogUp - q11EdgeS001G009082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (746458972213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (746458972213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (746458972213 : Int) = (1 : Int) * 1099511627776 * (746458972213 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G009082E2LogUp - q11EdgeS001G009082E2LogDown) / q11EdgeS001G009082E2LogDown) = N3.frac (1) (746458972213) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (326537684328619434568116131839352096334101015608961552823479088193301596255467008453112164867942442904946006885904726292485341319097814765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1392221524151930841167045507519426206317157972912049724802122731129407563003664230238051614572909243640484602584804535664386261913658125882631497064060827992064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (536005286798493373849312520394979089432105819571139144048817251484821911756410728641649871610570058801586571995149746230788710836758378464813126369663418776944640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-126461752794122925770961159452477731781939907745740374205069695592721437322414358173759345897613720795801238024490907498009952340274213832 : Int) * 1392221524151930841167045507519426206317157972912049724802122731129407563003664230238051614572909243640484602584804535664386261913658125882631497064060827992064 - (1324077093351794217648061318082239724993779171942466606058347208688537528157093388280875599677570704623399606922168206302954791422559098386677440561403 : Int) * 326537684328619434568116131839352096334101015608961552823479088193301596255467008453112164867942442904946006885904726292485341319097814765) * (536005286798493373849312520394979089432105819571139144048817251484821911756410728641649871610570058801586571995149746230788710836758378464813126369663418776944640 : Int) = (-207584519322115157125328242672682260694622907862072690186539018895639558233373808649957363103622943781950818164908601513608624514726372520470581879018119543339387 : Int) * 326537684328619434568116131839352096334101015608961552823479088193301596255467008453112164867942442904946006885904726292485341319097814765 * 1392221524151930841167045507519426206317157972912049724802122731129407563003664230238051614572909243640484602584804535664386261913658125882631497064060827992064 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G009082E2LogY * q11EdgeS001G009082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G009082E2LogY) * q11EdgeS001G009082E2LogP6) / ((1 : Rat) - (q11EdgeS001G009082E2LogY ^ 2))))) = N3.frac (-207584519322115157125328242672682260694622907862072690186539018895639558233373808649957363103622943781950818164908601513608624514726372520470581879018119543339387) (536005286798493373849312520394979089432105819571139144048817251484821911756410728641649871610570058801586571995149746230788710836758378464813126369663418776944640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G009082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (536005286798493373849312520394979089432105819571139144048817251484821911756410728641649871610570058801586571995149746230788710836758378464813126369663418776944640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (51117447547768914589816333808420094435892660100091852574235654018861952949181626190342890893036847953947694015040373442725058635402524801713287960974065664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-207584519322115157125328242672682260694622907862072690186539018895639558233373808649957363103622943781950818164908601513608624514726372520470581879018119543339387 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 536005286798493373849312520394979089432105819571139144048817251484821911756410728641649871610570058801586571995149746230788710836758378464813126369663418776944640) * (51117447547768914589816333808420094435892660100091852574235654018861952949181626190342890893036847953947694015040373442725058635402524801713287960974065664000000000000000000000 : Int) = (-90660631746417643558705719494455227143343239981472137302665893121151265951625208494902270870281913479372014343601258918672408027294323074753425336305356963477523385560451043979 : Int) * 536005286798493373849312520394979089432105819571139144048817251484821911756410728641649871610570058801586571995149746230788710836758378464813126369663418776944640 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G009082E2LogY * q11EdgeS001G009082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G009082E2LogY) * q11EdgeS001G009082E2LogP6) / ((1 : Rat) - (q11EdgeS001G009082E2LogY ^ 2))))) + ((q11EdgeS001G009082E2LogK : Rat) * L2.hi)) = N3.frac (-90660631746417643558705719494455227143343239981472137302665893121151265951625208494902270870281913479372014343601258918672408027294323074753425336305356963477523385560451043979) (51117447547768914589816333808420094435892660100091852574235654018861952949181626190342890893036847953947694015040373442725058635402524801713287960974065664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (326537684328619434568116131839352096334101015608961552823479088193301596255467008453112164867942442904946006885904726292485341319097814765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1392221524151930841167045507519426206317157972912049724802122731129407563003664230238051614572909243640484602584804535664386261913658125882631497064060827992064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (536005286798493373849312520394979089432105819571139144048817251484821911756410728641649871610570058801586571995149746230788710836758378464813126369663418776944640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-126461752794122925770961159452477731781939907745740374205069695592721437322414358173759345897613720795801238024490907498009952340274213832 : Int) * 1392221524151930841167045507519426206317157972912049724802122731129407563003664230238051614572909243640484602584804535664386261913658125882631497064060827992064 + (1324077093351794217648061318082239724993779171942466606058347208688537528157093388280875599677570704623399606922168206302954791422559098386677440561403 : Int) * 326537684328619434568116131839352096334101015608961552823479088193301596255467008453112164867942442904946006885904726292485341319097814765) * (536005286798493373849312520394979089432105819571139144048817251484821911756410728641649871610570058801586571995149746230788710836758378464813126369663418776944640 : Int) = (-207584518302575795244446695083675045771298319616862727790839732230712207543199911968995454127348732030221375604890904183539105661451183125100076121276490311059077 : Int) * 326537684328619434568116131839352096334101015608961552823479088193301596255467008453112164867942442904946006885904726292485341319097814765 * 1392221524151930841167045507519426206317157972912049724802122731129407563003664230238051614572909243640484602584804535664386261913658125882631497064060827992064 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G009082E2LogY * q11EdgeS001G009082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G009082E2LogY) * q11EdgeS001G009082E2LogP6) / ((1 : Rat) - (q11EdgeS001G009082E2LogY ^ 2))))) = N3.frac (-207584518302575795244446695083675045771298319616862727790839732230712207543199911968995454127348732030221375604890904183539105661451183125100076121276490311059077) (536005286798493373849312520394979089432105819571139144048817251484821911756410728641649871610570058801586571995149746230788710836758378464813126369663418776944640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (536005286798493373849312520394979089432105819571139144048817251484821911756410728641649871610570058801586571995149746230788710836758378464813126369663418776944640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (746458972213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (536005286798493373849312520394979089432105819571139144048817251484821911756410728641649871610570058801586571995149746230788710836758378464813126369663418776944640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-207584518302575795244446695083675045771298319616862727790839732230712207543199911968995454127348732030221375604890904183539105661451183125100076121276490311059077 : Int) * 746458972213 + (1 : Int) * 536005286798493373849312520394979089432105819571139144048817251484821911756410728641649871610570058801586571995149746230788710836758378464813126369663418776944640) * (536005286798493373849312520394979089432105819571139144048817251484821911756410728641649871610570058801586571995149746230788710836758378464813126369663418776944640 : Int) = (-207584518301857731282793963083265409587961338328115717050820084029036319341098085366918358773742039013887258253934313931394080840818578518879315742580430957233797 : Int) * 536005286798493373849312520394979089432105819571139144048817251484821911756410728641649871610570058801586571995149746230788710836758378464813126369663418776944640 * 746458972213 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G009082E2LogY * q11EdgeS001G009082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G009082E2LogY) * q11EdgeS001G009082E2LogP6) / ((1 : Rat) - (q11EdgeS001G009082E2LogY ^ 2))))) + ((q11EdgeS001G009082E2LogUp - q11EdgeS001G009082E2LogDown) / q11EdgeS001G009082E2LogDown)) = N3.frac (-207584518301857731282793963083265409587961338328115717050820084029036319341098085366918358773742039013887258253934313931394080840818578518879315742580430957233797) (536005286798493373849312520394979089432105819571139144048817251484821911756410728641649871610570058801586571995149746230788710836758378464813126369663418776944640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G009082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (536005286798493373849312520394979089432105819571139144048817251484821911756410728641649871610570058801586571995149746230788710836758378464813126369663418776944640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (51117447547768914589816333808420094435892660100091852574235654018861952949181626190342890893036847953947694015040373442725058635402524801713287960974065664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-207584518301857731282793963083265409587961338328115717050820084029036319341098085366918358773742039013887258253934313931394080840818578518879315742580430957233797 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 536005286798493373849312520394979089432105819571139144048817251484821911756410728641649871610570058801586571995149746230788710836758378464813126369663418776944640) * (51117447547768914589816333808420094435892660100091852574235654018861952949181626190342890893036847953947694015040373442725058635402524801713287960974065664000000000000000000000 : Int) = (-90660631649118313243725566395107746574041616200768885338613392729596861008123415798330096020448069654475501391350260641025607335890162241961825723295789193183790146125319318901 : Int) * 536005286798493373849312520394979089432105819571139144048817251484821911756410728641649871610570058801586571995149746230788710836758378464813126369663418776944640 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G009082E2LogY * q11EdgeS001G009082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G009082E2LogY) * q11EdgeS001G009082E2LogP6) / ((1 : Rat) - (q11EdgeS001G009082E2LogY ^ 2))))) + ((q11EdgeS001G009082E2LogUp - q11EdgeS001G009082E2LogDown) / q11EdgeS001G009082E2LogDown)) + ((q11EdgeS001G009082E2LogK : Rat) * L2.lo)) = N3.frac (-90660631649118313243725566395107746574041616200768885338613392729596861008123415798330096020448069654475501391350260641025607335890162241961825723295789193183790146125319318901) (51117447547768914589816333808420094435892660100091852574235654018861952949181626190342890893036847953947694015040373442725058635402524801713287960974065664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (51117447547768914589816333808420094435892660100091852574235654018861952949181626190342890893036847953947694015040373442725058635402524801713287960974065664000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1950066436584 : Int) * 51117447547768914589816333808420094435892660100091852574235654018861952949181626190342890893036847953947694015040373442725058635402524801713287960974065664000000000000000000000 ≤ (-90660631746417643558705719494455227143343239981472137302665893121151265951625208494902270870281913479372014343601258918672408027294323074753425336305356963477523385560451043979 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43091467689899027715096688772821035792601954086843030130957709031164759102909714258936754045871714240724376795146360593829007587536610746180222333399532529322018585891146039296 rfl
  have hInt115 : (-90660631746417643558705719494455227143343239981472137302665893121151265951625208494902270870281913479372014343601258918672408027294323074753425336305356963477523385560451043979 : Int) * 1099511627776 < ((-1950066436584 : Int)+1) * 51117447547768914589816333808420094435892660100091852574235654018861952949181626190342890893036847953947694015040373442725058635402524801713287960974065664000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8025979857869886874719645035599058643290706013248822443277944987697193846271911931406136847165133713223317219894012848896051047865914055533065627574533134677981414108853960703 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G009082E2LogY * q11EdgeS001G009082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G009082E2LogY) * q11EdgeS001G009082E2LogP6) / ((1 : Rat) - (q11EdgeS001G009082E2LogY ^ 2))))) + ((q11EdgeS001G009082E2LogK : Rat) * L2.hi))) = N3.frac (-1950066436584) 1099511627776 := root129_rdn_cert (-1950066436584 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (51117447547768914589816333808420094435892660100091852574235654018861952949181626190342890893036847953947694015040373442725058635402524801713287960974065664000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1950066434490 : Int)-1) * 51117447547768914589816333808420094435892660100091852574235654018861952949181626190342890893036847953947694015040373442725058635402524801713287960974065664000000000000000000000 < (-90660631649118313243725566395107746574041616200768885338613392729596861008123415798330096020448069654475501391350260641025607335890162241961825723295789193183790146125319318901 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36018806348091722626749831946922920110248189606629335296594989845814637847946522480564101966679817503963282892050967974712412052047649439270045392529589520561256387381846605823 rfl
  have hInt119 : (-90660631649118313243725566395107746574041616200768885338613392729596861008123415798330096020448069654475501391350260641025607335890162241961825723295789193183790146125319318901 : Int) * 1099511627776 ≤ (-1950066434490 : Int) * 51117447547768914589816333808420094435892660100091852574235654018861952949181626190342890893036847953947694015040373442725058635402524801713287960974065664000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15098641199677191963066501861497174325644470493462517277640664173047315101235103709778788926357030449984411122989405468012646583354875362443242568444476143438743612618153394176 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G009082E2LogY * q11EdgeS001G009082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G009082E2LogY) * q11EdgeS001G009082E2LogP6) / ((1 : Rat) - (q11EdgeS001G009082E2LogY ^ 2))))) + ((q11EdgeS001G009082E2LogUp - q11EdgeS001G009082E2LogDown) / q11EdgeS001G009082E2LogDown)) + ((q11EdgeS001G009082E2LogK : Rat) * L2.lo))) = N3.frac (-1950066434490) 1099511627776 := root129_rup_cert (-1950066434490 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G009082E2LogPositive.lo = N3.frac (-243758304573) (137438953472) := rfl
  have hBridge122 : q11EdgeS001G009082E2LogPositive.hi = N3.frac (-975033217245) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1950066436584 : Int) * 137438953472 = (-243758304573 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G009082E2LogY * q11EdgeS001G009082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G009082E2LogY) * q11EdgeS001G009082E2LogP6) / ((1 : Rat) - (q11EdgeS001G009082E2LogY ^ 2))))) + ((q11EdgeS001G009082E2LogK : Rat) * L2.hi))) = q11EdgeS001G009082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1950066434490 : Int) * 549755813888 = (-975033217245 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G009082E2LogY * q11EdgeS001G009082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G009082E2LogY) * q11EdgeS001G009082E2LogP6) / ((1 : Rat) - (q11EdgeS001G009082E2LogY ^ 2))))) + ((q11EdgeS001G009082E2LogUp - q11EdgeS001G009082E2LogDown) / q11EdgeS001G009082E2LogDown)) + ((q11EdgeS001G009082E2LogK : Rat) * L2.lo))) = q11EdgeS001G009082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G009082E2LogValue : QI := ⟨((-243758304573 : Rat) / 137438953472), ((-975033217245 : Rat) / 549755813888)⟩
theorem q11EdgeS001G009082E2LogValue_exact : logI q11EdgeS001G009082E2LogArgument = q11EdgeS001G009082E2LogValue := by
  refine q11LogI082_exact q11EdgeS001G009082E2LogArgument q11EdgeS001G009082E2LogK q11EdgeS001G009082E2LogPositive q11EdgeS001G009082E2LogValue q11EdgeS001G009082E2LogK_exact q11EdgeS001G009082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082E2LogArgument = N3.frac (4255380849994776722822099701117349336171441) (25072192307138922358311448679890686025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25072192307138922358311448679890686025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25072192307138922358311448679890686024999999 rfl
  have hInt7 : (0 : Int) * 25072192307138922358311448679890686025000000 < (4255380849994776722822099701117349336171441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4255380849994776722822099701117349336171440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G009082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G009082E2LogPositive.lo = N3.frac (-243758304573) (137438953472) := rfl
  have hBridge10 : q11EdgeS001G009082E2LogPositive.hi = N3.frac (-975033217245) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G009082E2LogValue.lo = N3.frac (-243758304573) (137438953472) := rfl
  have hBridge12 : q11EdgeS001G009082E2LogValue.hi = N3.frac (-975033217245) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-243758304573 : Int) * 137438953472 = (-243758304573 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS001G009082E2LogPositive.lo = q11EdgeS001G009082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-975033217245 : Int) * 549755813888 = (-975033217245 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G009082E2LogPositive.hi = q11EdgeS001G009082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G009082E2AtanMagnitude : Rat := ((2016488400228163950521 : Rat) / 434919971650000000000)
def q11EdgeS001G009082E2AtanReduced : Rat := ((434919971650000000000 : Rat) / 2016488400228163950521)
def q11EdgeS001G009082E2AtanRatio : Rat := ((-276808513628163950521 : Rat) / 8500873572562655802084)
def q11EdgeS001G009082E2AtanDown : Rat := ((-35802694489 : Rat) / 1099511627776)
def q11EdgeS001G009082E2AtanUp : Rat := ((-4475336811 : Rat) / 137438953472)
def q11EdgeS001G009082E2AtanIndex : Nat := 1
theorem q11EdgeS001G009082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G009082E2AtanArgument = q11EdgeS001G009082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS001G009082E2AtanArgument = N3.frac (2016488400228163950521) (434919971650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (434919971650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434919971649999999999 rfl
  have hInt5 : (0 : Int) * 434919971650000000000 ≤ (2016488400228163950521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2016488400228163950521 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G009082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G009082E2AtanMagnitude = N3.frac (2016488400228163950521) (434919971650000000000) := rfl
  have hInt8 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2016488400228163950521 : Int) * 434919971650000000000 = (2016488400228163950521 : Int) * 434919971650000000000 := rfl
  have hBridge11 : q11EdgeS001G009082E2AtanArgument = q11EdgeS001G009082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G009082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS001G009082E2AtanMagnitude = q11EdgeS001G009082E2AtanReduced := by
  have hBridge1 : q11EdgeS001G009082E2AtanMagnitude = N3.frac (2016488400228163950521) (434919971650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (434919971650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434919971649999999999 rfl
  have hInt5 : (1 : Int) * 434919971650000000000 < (2016488400228163950521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1581568428578163950520 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G009082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2016488400228163950521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2016488400228163950521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 434919971650000000000 * (2016488400228163950521 : Int) = (434919971650000000000 : Int) * 1 * (2016488400228163950521 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G009082E2AtanMagnitude) = N3.frac (434919971650000000000) (2016488400228163950521) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G009082E2AtanReduced = N3.frac (434919971650000000000) (2016488400228163950521) := rfl
  have hInt14 : (2016488400228163950521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2016488400228163950521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (434919971650000000000 : Int) * 2016488400228163950521 = (434919971650000000000 : Int) * 2016488400228163950521 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G009082E2AtanMagnitude) = q11EdgeS001G009082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G009082E2AtanIndex_exact : atIdx q11EdgeS001G009082E2AtanReduced = q11EdgeS001G009082E2AtanIndex := by
  have hBridge1 : q11EdgeS001G009082E2AtanReduced = N3.frac (434919971650000000000) (2016488400228163950521) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2016488400228163950521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2016488400228163950520 rfl
  have hInt12 : (1 : Int) * 2016488400228163950521 ≤ (434919971650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1462871372971836049479 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS001G009082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2016488400228163950521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2016488400228163950520 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (434919971650000000000 : Int) * 8 < (3 : Int) * 2016488400228163950521 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2570105427484491851562 rfl
  have hBridge25 : q11EdgeS001G009082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS001G009082E2AtanIndex]
theorem q11EdgeS001G009082E2AtanRatio_exact : (q11EdgeS001G009082E2AtanReduced - (q11EdgeS001G009082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS001G009082E2AtanReduced * ((q11EdgeS001G009082E2AtanIndex : Rat) / 4)) = q11EdgeS001G009082E2AtanRatio := by
  have hBridge1 : q11EdgeS001G009082E2AtanReduced = N3.frac (434919971650000000000) (2016488400228163950521) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS001G009082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS001G009082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS001G009082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G009082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2016488400228163950521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8065953600912655802084 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((434919971650000000000 : Int) * 4 - (1 : Int) * 2016488400228163950521) * (8065953600912655802084 : Int) = (-276808513628163950521 : Int) * 2016488400228163950521 * 4 := rfl
  have hBridge16 : (q11EdgeS001G009082E2AtanReduced - ((q11EdgeS001G009082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-276808513628163950521) (8065953600912655802084) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2016488400228163950521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2016488400228163950521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (434919971650000000000 : Int) * (1 : Int) * (2016488400228163950521 : Int) = (108729992912500000000 : Int) * 2016488400228163950521 * 4 := rfl
  have hBridge22 : (q11EdgeS001G009082E2AtanReduced * ((q11EdgeS001G009082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (108729992912500000000) (2016488400228163950521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2016488400228163950521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2016488400228163950521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2016488400228163950521 + (108729992912500000000 : Int) * 1) * (2016488400228163950521 : Int) = (2125218393140663950521 : Int) * 1 * 2016488400228163950521 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G009082E2AtanReduced * ((q11EdgeS001G009082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2125218393140663950521) (2016488400228163950521) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8065953600912655802084 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2016488400228163950521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8500873572562655802084 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2125218393140663950521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-276808513628163950521 : Int) * 2016488400228163950521 * (8500873572562655802084 : Int) = (-276808513628163950521 : Int) * 8065953600912655802084 * (2125218393140663950521 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G009082E2AtanReduced - ((q11EdgeS001G009082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G009082E2AtanReduced * ((q11EdgeS001G009082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-276808513628163950521) (8500873572562655802084) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G009082E2AtanRatio = N3.frac (-276808513628163950521) (8500873572562655802084) := rfl
  have hInt35 : (8500873572562655802084 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8500873572562655802084 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-276808513628163950521 : Int) * 8500873572562655802084 = (-276808513628163950521 : Int) * 8500873572562655802084 := rfl
  have hBridge38 : ((q11EdgeS001G009082E2AtanReduced - ((q11EdgeS001G009082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G009082E2AtanReduced * ((q11EdgeS001G009082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G009082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G009082E2AtanDown_exact : rdn q11EdgeS001G009082E2AtanRatio = q11EdgeS001G009082E2AtanDown := by
  have hBridge1 : q11EdgeS001G009082E2AtanRatio = N3.frac (-276808513628163950521) (8500873572562655802084) := rfl
  have hInt2 : 0 < (8500873572562655802084 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-35802694489 : Int) * 8500873572562655802084 ≤ (-276808513628163950521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6517113656929268243780 rfl
  have hInt4 : (-276808513628163950521 : Int) * 1099511627776 < ((-35802694489 : Int)+1) * 8500873572562655802084 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1983759915633387558303 rfl
  have hBridge5 : (rdn q11EdgeS001G009082E2AtanRatio) = N3.frac (-35802694489) 1099511627776 := root129_rdn_cert (-35802694489 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G009082E2AtanDown = N3.frac (-35802694489) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-35802694489 : Int) * 1099511627776 = (-35802694489 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G009082E2AtanRatio) = q11EdgeS001G009082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G009082E2AtanUp_exact : rup q11EdgeS001G009082E2AtanRatio = q11EdgeS001G009082E2AtanUp := by
  have hBridge1 : q11EdgeS001G009082E2AtanRatio = N3.frac (-276808513628163950521) (8500873572562655802084) := rfl
  have hInt2 : 0 < (8500873572562655802084 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-35802694488 : Int)-1) * 8500873572562655802084 < (-276808513628163950521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6517113656929268243779 rfl
  have hInt4 : (-276808513628163950521 : Int) * 1099511627776 ≤ (-35802694488 : Int) * 8500873572562655802084 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1983759915633387558304 rfl
  have hBridge5 : (rup q11EdgeS001G009082E2AtanRatio) = N3.frac (-35802694488) 1099511627776 := root129_rup_cert (-35802694488 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G009082E2AtanUp = N3.frac (-4475336811) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-35802694488 : Int) * 137438953472 = (-4475336811 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G009082E2AtanRatio) = q11EdgeS001G009082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G009082E2AtanH0 : Rat := ((8944335472698136547788593744336444586552689930493042378765143813896166086356557308444107080120117901256119102892520808325173 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G009082E2AtanH1 : Rat := ((2465496705886822469093555217061214653890354606118695396053327670724206590151607978234217204696674427 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G009082E2AtanH2 : Rat := ((1223498446524280891627404880982452615269206843848703424485164945592175604693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G009082E2AtanH3 : Rat := ((144569443259273422203213956883799474784856691109215 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G009082E2AtanH4 : Rat := ((13286647519366866883027847 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G009082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G009082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G009082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G009082E2AtanP1 : Rat := ((1281832932672670971121 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G009082E2AtanP2 : Rat := ((1643095667284220230819123748932869215996641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G009082E2AtanP3 : Rat := ((2106174137856691253961378088149786363806462958142758409344004561 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G009082E2AtanP4 : Rat := ((2699763371848176948546065324823662546674824229635902130567085236815123640606923282881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G009082E2AtanP5 : Rat := ((3460645600458407365947634672934175956235414186210579724441016686216118442868498211661161711623507664679601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G009082E2AtanP6 : Rat := ((4435969498976376694709026556893090850860708003535466233529911070197462362482963280937894556273464765097533244752546035988802721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G009082E2AtanH6_exact : hsum (-q11EdgeS001G009082E2AtanDown ^ 2) 6 0 = q11EdgeS001G009082E2AtanH6 := by
  have hBridge1 : q11EdgeS001G009082E2AtanDown = N3.frac (-35802694489) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-35802694489 : Int) * (-35802694489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1281832932672670971121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082E2AtanDown * q11EdgeS001G009082E2AtanDown) = N3.frac (1281832932672670971121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082E2AtanDown ^ 2) = (q11EdgeS001G009082E2AtanDown * q11EdgeS001G009082E2AtanDown) := pow_two q11EdgeS001G009082E2AtanDown
  have hBridge8 : (q11EdgeS001G009082E2AtanDown ^ 2) = N3.frac (1281832932672670971121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082E2AtanDown ^ 2)) = N3.frac (-1281832932672670971121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1281832932672670971121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G009082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G009082E2AtanH5_exact : hsum (-q11EdgeS001G009082E2AtanDown ^ 2) 5 1 = q11EdgeS001G009082E2AtanH5 := by
  have hBridge1 : q11EdgeS001G009082E2AtanDown = N3.frac (-35802694489) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-35802694489 : Int) * (-35802694489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1281832932672670971121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082E2AtanDown * q11EdgeS001G009082E2AtanDown) = N3.frac (1281832932672670971121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082E2AtanDown ^ 2) = (q11EdgeS001G009082E2AtanDown * q11EdgeS001G009082E2AtanDown) := pow_two q11EdgeS001G009082E2AtanDown
  have hBridge8 : (q11EdgeS001G009082E2AtanDown ^ 2) = N3.frac (1281832932672670971121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082E2AtanDown ^ 2)) = N3.frac (-1281832932672670971121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1281832932672670971121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1281832932672670971121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G009082E2AtanDown ^ 2)) * q11EdgeS001G009082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G009082E2AtanDown ^ 2)) * q11EdgeS001G009082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G009082E2AtanDown ^ 2)) * q11EdgeS001G009082E2AtanH6)) = q11EdgeS001G009082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082E2AtanDown ^ 2) 5 0 q11EdgeS001G009082E2AtanH6 q11EdgeS001G009082E2AtanH5 q11EdgeS001G009082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_79a657193edd6835 : q11EdgeS001G009082E2AtanH4 = N3.frac (13286647519366866883027847) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G009082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082E2AtanH4_exact : hsum (-q11EdgeS001G009082E2AtanDown ^ 2) 4 2 = q11EdgeS001G009082E2AtanH4 := by
  have hBridge1 : q11EdgeS001G009082E2AtanDown = N3.frac (-35802694489) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-35802694489 : Int) * (-35802694489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1281832932672670971121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082E2AtanDown * q11EdgeS001G009082E2AtanDown) = N3.frac (1281832932672670971121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082E2AtanDown ^ 2) = (q11EdgeS001G009082E2AtanDown * q11EdgeS001G009082E2AtanDown) := pow_two q11EdgeS001G009082E2AtanDown
  have hBridge8 : (q11EdgeS001G009082E2AtanDown ^ 2) = N3.frac (1281832932672670971121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082E2AtanDown ^ 2)) = N3.frac (-1281832932672670971121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1281832932672670971121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082E2AtanH4 = N3.frac (13286647519366866883027847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_79a657193edd6835
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1281832932672670971121 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1281832932672670971121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G009082E2AtanDown ^ 2)) * q11EdgeS001G009082E2AtanH5) = N3.frac (-1281832932672670971121) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1281832932672670971121 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13286647519366866883027847 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G009082E2AtanDown ^ 2)) * q11EdgeS001G009082E2AtanH5)) = N3.frac (13286647519366866883027847) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13286647519366866883027847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13286647519366866883027847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G009082E2AtanDown ^ 2)) * q11EdgeS001G009082E2AtanH5)) = q11EdgeS001G009082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082E2AtanDown ^ 2) 4 1 q11EdgeS001G009082E2AtanH5 q11EdgeS001G009082E2AtanH4 q11EdgeS001G009082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_55b1296caf3d0240 : q11EdgeS001G009082E2AtanH3 = N3.frac (144569443259273422203213956883799474784856691109215) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G009082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082E2AtanH3_exact : hsum (-q11EdgeS001G009082E2AtanDown ^ 2) 3 3 = q11EdgeS001G009082E2AtanH3 := by
  have hBridge1 : q11EdgeS001G009082E2AtanDown = N3.frac (-35802694489) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-35802694489 : Int) * (-35802694489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1281832932672670971121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082E2AtanDown * q11EdgeS001G009082E2AtanDown) = N3.frac (1281832932672670971121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082E2AtanDown ^ 2) = (q11EdgeS001G009082E2AtanDown * q11EdgeS001G009082E2AtanDown) := pow_two q11EdgeS001G009082E2AtanDown
  have hBridge8 : (q11EdgeS001G009082E2AtanDown ^ 2) = N3.frac (1281832932672670971121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082E2AtanDown ^ 2)) = N3.frac (-1281832932672670971121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1281832932672670971121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082E2AtanH3 = N3.frac (144569443259273422203213956883799474784856691109215) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_55b1296caf3d0240
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082E2AtanH4 = N3.frac (13286647519366866883027847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_79a657193edd6835
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1281832932672670971121 : Int) * (13286647519366866883027847 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-17031262355138099850120222158934880154375806487 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082E2AtanDown ^ 2)) * q11EdgeS001G009082E2AtanH4) = N3.frac (-17031262355138099850120222158934880154375806487) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-17031262355138099850120222158934880154375806487 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144569443259273422203213956883799474784856691109215 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G009082E2AtanDown ^ 2)) * q11EdgeS001G009082E2AtanH4)) = N3.frac (144569443259273422203213956883799474784856691109215) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144569443259273422203213956883799474784856691109215 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144569443259273422203213956883799474784856691109215 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G009082E2AtanDown ^ 2)) * q11EdgeS001G009082E2AtanH4)) = q11EdgeS001G009082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082E2AtanDown ^ 2) 3 2 q11EdgeS001G009082E2AtanH4 q11EdgeS001G009082E2AtanH3 q11EdgeS001G009082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d62f9fc3358b58cf : q11EdgeS001G009082E2AtanH2 = N3.frac (1223498446524280891627404880982452615269206843848703424485164945592175604693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G009082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082E2AtanH2_exact : hsum (-q11EdgeS001G009082E2AtanDown ^ 2) 2 4 = q11EdgeS001G009082E2AtanH2 := by
  have hBridge1 : q11EdgeS001G009082E2AtanDown = N3.frac (-35802694489) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-35802694489 : Int) * (-35802694489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1281832932672670971121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082E2AtanDown * q11EdgeS001G009082E2AtanDown) = N3.frac (1281832932672670971121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082E2AtanDown ^ 2) = (q11EdgeS001G009082E2AtanDown * q11EdgeS001G009082E2AtanDown) := pow_two q11EdgeS001G009082E2AtanDown
  have hBridge8 : (q11EdgeS001G009082E2AtanDown ^ 2) = N3.frac (1281832932672670971121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082E2AtanDown ^ 2)) = N3.frac (-1281832932672670971121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1281832932672670971121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082E2AtanH2 = N3.frac (1223498446524280891627404880982452615269206843848703424485164945592175604693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d62f9fc3358b58cf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082E2AtanH3 = N3.frac (144569443259273422203213956883799474784856691109215) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_55b1296caf3d0240
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1281832932672670971121 : Int) * (144569443259273422203213956883799474784856691109215 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-185313873427889754764057406477983239847899337220102698621630380721980015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082E2AtanDown ^ 2)) * q11EdgeS001G009082E2AtanH3) = N3.frac (-185313873427889754764057406477983239847899337220102698621630380721980015) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-185313873427889754764057406477983239847899337220102698621630380721980015 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223498446524280891627404880982452615269206843848703424485164945592175604693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G009082E2AtanDown ^ 2)) * q11EdgeS001G009082E2AtanH3)) = N3.frac (1223498446524280891627404880982452615269206843848703424485164945592175604693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223498446524280891627404880982452615269206843848703424485164945592175604693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223498446524280891627404880982452615269206843848703424485164945592175604693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G009082E2AtanDown ^ 2)) * q11EdgeS001G009082E2AtanH3)) = q11EdgeS001G009082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082E2AtanDown ^ 2) 2 3 q11EdgeS001G009082E2AtanH3 q11EdgeS001G009082E2AtanH2 q11EdgeS001G009082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d6c8176268f534da : q11EdgeS001G009082E2AtanH1 = N3.frac (2465496705886822469093555217061214653890354606118695396053327670724206590151607978234217204696674427) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G009082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082E2AtanH1_exact : hsum (-q11EdgeS001G009082E2AtanDown ^ 2) 1 5 = q11EdgeS001G009082E2AtanH1 := by
  have hBridge1 : q11EdgeS001G009082E2AtanDown = N3.frac (-35802694489) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-35802694489 : Int) * (-35802694489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1281832932672670971121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082E2AtanDown * q11EdgeS001G009082E2AtanDown) = N3.frac (1281832932672670971121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082E2AtanDown ^ 2) = (q11EdgeS001G009082E2AtanDown * q11EdgeS001G009082E2AtanDown) := pow_two q11EdgeS001G009082E2AtanDown
  have hBridge8 : (q11EdgeS001G009082E2AtanDown ^ 2) = N3.frac (1281832932672670971121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082E2AtanDown ^ 2)) = N3.frac (-1281832932672670971121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1281832932672670971121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082E2AtanH1 = N3.frac (2465496705886822469093555217061214653890354606118695396053327670724206590151607978234217204696674427) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d6c8176268f534da
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082E2AtanH2 = N3.frac (1223498446524280891627404880982452615269206843848703424485164945592175604693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d62f9fc3358b58cf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1281832932672670971121 : Int) * (1223498446524280891627404880982452615269206843848703424485164945592175604693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1568320601828676072694853564618038475769117203238553235505386310457193125031857042304005715070853 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082E2AtanDown ^ 2)) * q11EdgeS001G009082E2AtanH2) = N3.frac (-1568320601828676072694853564618038475769117203238553235505386310457193125031857042304005715070853) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1568320601828676072694853564618038475769117203238553235505386310457193125031857042304005715070853 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465496705886822469093555217061214653890354606118695396053327670724206590151607978234217204696674427 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G009082E2AtanDown ^ 2)) * q11EdgeS001G009082E2AtanH2)) = N3.frac (2465496705886822469093555217061214653890354606118695396053327670724206590151607978234217204696674427) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465496705886822469093555217061214653890354606118695396053327670724206590151607978234217204696674427 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465496705886822469093555217061214653890354606118695396053327670724206590151607978234217204696674427 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G009082E2AtanDown ^ 2)) * q11EdgeS001G009082E2AtanH2)) = q11EdgeS001G009082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082E2AtanDown ^ 2) 1 4 q11EdgeS001G009082E2AtanH2 q11EdgeS001G009082E2AtanH1 q11EdgeS001G009082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5e3e622d71a1e24b : q11EdgeS001G009082E2AtanH0 = N3.frac (8944335472698136547788593744336444586552689930493042378765143813896166086356557308444107080120117901256119102892520808325173) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G009082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082E2AtanH0_exact : hsum (-q11EdgeS001G009082E2AtanDown ^ 2) 0 6 = q11EdgeS001G009082E2AtanH0 := by
  have hBridge1 : q11EdgeS001G009082E2AtanDown = N3.frac (-35802694489) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-35802694489 : Int) * (-35802694489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1281832932672670971121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082E2AtanDown * q11EdgeS001G009082E2AtanDown) = N3.frac (1281832932672670971121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082E2AtanDown ^ 2) = (q11EdgeS001G009082E2AtanDown * q11EdgeS001G009082E2AtanDown) := pow_two q11EdgeS001G009082E2AtanDown
  have hBridge8 : (q11EdgeS001G009082E2AtanDown ^ 2) = N3.frac (1281832932672670971121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082E2AtanDown ^ 2)) = N3.frac (-1281832932672670971121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1281832932672670971121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082E2AtanH0 = N3.frac (8944335472698136547788593744336444586552689930493042378765143813896166086356557308444107080120117901256119102892520808325173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5e3e622d71a1e24b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082E2AtanH1 = N3.frac (2465496705886822469093555217061214653890354606118695396053327670724206590151607978234217204696674427) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d6c8176268f534da
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1281832932672670971121 : Int) * (2465496705886822469093555217061214653890354606118695396053327670724206590151607978234217204696674427 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-3160354873001715369166186653991557999740641660217093193090856517177923931797430947614068995559684669285387993049256222667 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082E2AtanDown ^ 2)) * q11EdgeS001G009082E2AtanH1) = N3.frac (-3160354873001715369166186653991557999740641660217093193090856517177923931797430947614068995559684669285387993049256222667) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-3160354873001715369166186653991557999740641660217093193090856517177923931797430947614068995559684669285387993049256222667 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8944335472698136547788593744336444586552689930493042378765143813896166086356557308444107080120117901256119102892520808325173 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G009082E2AtanDown ^ 2)) * q11EdgeS001G009082E2AtanH1)) = N3.frac (8944335472698136547788593744336444586552689930493042378765143813896166086356557308444107080120117901256119102892520808325173) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8944335472698136547788593744336444586552689930493042378765143813896166086356557308444107080120117901256119102892520808325173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8944335472698136547788593744336444586552689930493042378765143813896166086356557308444107080120117901256119102892520808325173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G009082E2AtanDown ^ 2)) * q11EdgeS001G009082E2AtanH1)) = q11EdgeS001G009082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082E2AtanDown ^ 2) 0 5 q11EdgeS001G009082E2AtanH1 q11EdgeS001G009082E2AtanH0 q11EdgeS001G009082E2AtanH1_exact hBridge33
theorem q11EdgeS001G009082E2AtanP0_exact : (q11EdgeS001G009082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G009082E2AtanP0 := by
  have hBridge1 : q11EdgeS001G009082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G009082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_901850b3671f4b7f : q11EdgeS001G009082E2AtanP1 = N3.frac (1281832932672670971121) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G009082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082E2AtanP1_exact : (q11EdgeS001G009082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G009082E2AtanP1 := by
  have hBridge1 : q11EdgeS001G009082E2AtanP1 = N3.frac (1281832932672670971121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_901850b3671f4b7f
  have hBridge2 : q11EdgeS001G009082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G009082E2AtanDown = N3.frac (-35802694489) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-35802694489 : Int) * (-35802694489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1281832932672670971121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G009082E2AtanDown * q11EdgeS001G009082E2AtanDown) = N3.frac (1281832932672670971121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082E2AtanDown ^ 2) = (q11EdgeS001G009082E2AtanDown * q11EdgeS001G009082E2AtanDown) := pow_two q11EdgeS001G009082E2AtanDown
  have hBridge10 : (q11EdgeS001G009082E2AtanDown ^ 2) = N3.frac (1281832932672670971121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1281832932672670971121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1281832932672670971121 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082E2AtanP0 * (q11EdgeS001G009082E2AtanDown ^ 2)) = N3.frac (1281832932672670971121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1281832932672670971121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1281832932672670971121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082E2AtanP0 * (q11EdgeS001G009082E2AtanDown ^ 2)) = q11EdgeS001G009082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082E2AtanDown ^ 2) 0 q11EdgeS001G009082E2AtanP0 q11EdgeS001G009082E2AtanP1 q11EdgeS001G009082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cf523ded19c41f6f : q11EdgeS001G009082E2AtanP2 = N3.frac (1643095667284220230819123748932869215996641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G009082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082E2AtanP2_exact : (q11EdgeS001G009082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G009082E2AtanP2 := by
  have hBridge1 : q11EdgeS001G009082E2AtanP2 = N3.frac (1643095667284220230819123748932869215996641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cf523ded19c41f6f
  have hBridge2 : q11EdgeS001G009082E2AtanP1 = N3.frac (1281832932672670971121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_901850b3671f4b7f
  have hBridge3 : q11EdgeS001G009082E2AtanDown = N3.frac (-35802694489) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-35802694489 : Int) * (-35802694489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1281832932672670971121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G009082E2AtanDown * q11EdgeS001G009082E2AtanDown) = N3.frac (1281832932672670971121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082E2AtanDown ^ 2) = (q11EdgeS001G009082E2AtanDown * q11EdgeS001G009082E2AtanDown) := pow_two q11EdgeS001G009082E2AtanDown
  have hBridge10 : (q11EdgeS001G009082E2AtanDown ^ 2) = N3.frac (1281832932672670971121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1281832932672670971121 : Int) * (1281832932672670971121 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1643095667284220230819123748932869215996641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082E2AtanP1 * (q11EdgeS001G009082E2AtanDown ^ 2)) = N3.frac (1643095667284220230819123748932869215996641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1643095667284220230819123748932869215996641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1643095667284220230819123748932869215996641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082E2AtanP1 * (q11EdgeS001G009082E2AtanDown ^ 2)) = q11EdgeS001G009082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082E2AtanDown ^ 2) 1 q11EdgeS001G009082E2AtanP1 q11EdgeS001G009082E2AtanP2 q11EdgeS001G009082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d93b3dcf0ac4cc80 : q11EdgeS001G009082E2AtanP3 = N3.frac (2106174137856691253961378088149786363806462958142758409344004561) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G009082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082E2AtanP3_exact : (q11EdgeS001G009082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G009082E2AtanP3 := by
  have hBridge1 : q11EdgeS001G009082E2AtanP3 = N3.frac (2106174137856691253961378088149786363806462958142758409344004561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d93b3dcf0ac4cc80
  have hBridge2 : q11EdgeS001G009082E2AtanP2 = N3.frac (1643095667284220230819123748932869215996641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cf523ded19c41f6f
  have hBridge3 : q11EdgeS001G009082E2AtanDown = N3.frac (-35802694489) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-35802694489 : Int) * (-35802694489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1281832932672670971121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G009082E2AtanDown * q11EdgeS001G009082E2AtanDown) = N3.frac (1281832932672670971121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082E2AtanDown ^ 2) = (q11EdgeS001G009082E2AtanDown * q11EdgeS001G009082E2AtanDown) := pow_two q11EdgeS001G009082E2AtanDown
  have hBridge10 : (q11EdgeS001G009082E2AtanDown ^ 2) = N3.frac (1281832932672670971121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1643095667284220230819123748932869215996641 : Int) * (1281832932672670971121 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2106174137856691253961378088149786363806462958142758409344004561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082E2AtanP2 * (q11EdgeS001G009082E2AtanDown ^ 2)) = N3.frac (2106174137856691253961378088149786363806462958142758409344004561) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2106174137856691253961378088149786363806462958142758409344004561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2106174137856691253961378088149786363806462958142758409344004561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082E2AtanP2 * (q11EdgeS001G009082E2AtanDown ^ 2)) = q11EdgeS001G009082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082E2AtanDown ^ 2) 2 q11EdgeS001G009082E2AtanP2 q11EdgeS001G009082E2AtanP3 q11EdgeS001G009082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4b7790629053b63c : q11EdgeS001G009082E2AtanP4 = N3.frac (2699763371848176948546065324823662546674824229635902130567085236815123640606923282881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G009082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082E2AtanP4_exact : (q11EdgeS001G009082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G009082E2AtanP4 := by
  have hBridge1 : q11EdgeS001G009082E2AtanP4 = N3.frac (2699763371848176948546065324823662546674824229635902130567085236815123640606923282881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4b7790629053b63c
  have hBridge2 : q11EdgeS001G009082E2AtanP3 = N3.frac (2106174137856691253961378088149786363806462958142758409344004561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d93b3dcf0ac4cc80
  have hBridge3 : q11EdgeS001G009082E2AtanDown = N3.frac (-35802694489) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-35802694489 : Int) * (-35802694489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1281832932672670971121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G009082E2AtanDown * q11EdgeS001G009082E2AtanDown) = N3.frac (1281832932672670971121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082E2AtanDown ^ 2) = (q11EdgeS001G009082E2AtanDown * q11EdgeS001G009082E2AtanDown) := pow_two q11EdgeS001G009082E2AtanDown
  have hBridge10 : (q11EdgeS001G009082E2AtanDown ^ 2) = N3.frac (1281832932672670971121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2106174137856691253961378088149786363806462958142758409344004561 : Int) * (1281832932672670971121 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2699763371848176948546065324823662546674824229635902130567085236815123640606923282881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082E2AtanP3 * (q11EdgeS001G009082E2AtanDown ^ 2)) = N3.frac (2699763371848176948546065324823662546674824229635902130567085236815123640606923282881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2699763371848176948546065324823662546674824229635902130567085236815123640606923282881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2699763371848176948546065324823662546674824229635902130567085236815123640606923282881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082E2AtanP3 * (q11EdgeS001G009082E2AtanDown ^ 2)) = q11EdgeS001G009082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082E2AtanDown ^ 2) 3 q11EdgeS001G009082E2AtanP3 q11EdgeS001G009082E2AtanP4 q11EdgeS001G009082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_de78fbce87c97ca6 : q11EdgeS001G009082E2AtanP5 = N3.frac (3460645600458407365947634672934175956235414186210579724441016686216118442868498211661161711623507664679601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G009082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082E2AtanP5_exact : (q11EdgeS001G009082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G009082E2AtanP5 := by
  have hBridge1 : q11EdgeS001G009082E2AtanP5 = N3.frac (3460645600458407365947634672934175956235414186210579724441016686216118442868498211661161711623507664679601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_de78fbce87c97ca6
  have hBridge2 : q11EdgeS001G009082E2AtanP4 = N3.frac (2699763371848176948546065324823662546674824229635902130567085236815123640606923282881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4b7790629053b63c
  have hBridge3 : q11EdgeS001G009082E2AtanDown = N3.frac (-35802694489) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-35802694489 : Int) * (-35802694489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1281832932672670971121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G009082E2AtanDown * q11EdgeS001G009082E2AtanDown) = N3.frac (1281832932672670971121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082E2AtanDown ^ 2) = (q11EdgeS001G009082E2AtanDown * q11EdgeS001G009082E2AtanDown) := pow_two q11EdgeS001G009082E2AtanDown
  have hBridge10 : (q11EdgeS001G009082E2AtanDown ^ 2) = N3.frac (1281832932672670971121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2699763371848176948546065324823662546674824229635902130567085236815123640606923282881 : Int) * (1281832932672670971121 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3460645600458407365947634672934175956235414186210579724441016686216118442868498211661161711623507664679601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082E2AtanP4 * (q11EdgeS001G009082E2AtanDown ^ 2)) = N3.frac (3460645600458407365947634672934175956235414186210579724441016686216118442868498211661161711623507664679601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3460645600458407365947634672934175956235414186210579724441016686216118442868498211661161711623507664679601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3460645600458407365947634672934175956235414186210579724441016686216118442868498211661161711623507664679601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082E2AtanP4 * (q11EdgeS001G009082E2AtanDown ^ 2)) = q11EdgeS001G009082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082E2AtanDown ^ 2) 4 q11EdgeS001G009082E2AtanP4 q11EdgeS001G009082E2AtanP5 q11EdgeS001G009082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_47c58eb775e89a0a : q11EdgeS001G009082E2AtanP6 = N3.frac (4435969498976376694709026556893090850860708003535466233529911070197462362482963280937894556273464765097533244752546035988802721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G009082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082E2AtanP6_exact : (q11EdgeS001G009082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G009082E2AtanP6 := by
  have hBridge1 : q11EdgeS001G009082E2AtanP6 = N3.frac (4435969498976376694709026556893090850860708003535466233529911070197462362482963280937894556273464765097533244752546035988802721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_47c58eb775e89a0a
  have hBridge2 : q11EdgeS001G009082E2AtanP5 = N3.frac (3460645600458407365947634672934175956235414186210579724441016686216118442868498211661161711623507664679601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_de78fbce87c97ca6
  have hBridge3 : q11EdgeS001G009082E2AtanDown = N3.frac (-35802694489) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-35802694489 : Int) * (-35802694489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1281832932672670971121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G009082E2AtanDown * q11EdgeS001G009082E2AtanDown) = N3.frac (1281832932672670971121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082E2AtanDown ^ 2) = (q11EdgeS001G009082E2AtanDown * q11EdgeS001G009082E2AtanDown) := pow_two q11EdgeS001G009082E2AtanDown
  have hBridge10 : (q11EdgeS001G009082E2AtanDown ^ 2) = N3.frac (1281832932672670971121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3460645600458407365947634672934175956235414186210579724441016686216118442868498211661161711623507664679601 : Int) * (1281832932672670971121 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4435969498976376694709026556893090850860708003535466233529911070197462362482963280937894556273464765097533244752546035988802721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082E2AtanP5 * (q11EdgeS001G009082E2AtanDown ^ 2)) = N3.frac (4435969498976376694709026556893090850860708003535466233529911070197462362482963280937894556273464765097533244752546035988802721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4435969498976376694709026556893090850860708003535466233529911070197462362482963280937894556273464765097533244752546035988802721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4435969498976376694709026556893090850860708003535466233529911070197462362482963280937894556273464765097533244752546035988802721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082E2AtanP5 * (q11EdgeS001G009082E2AtanDown ^ 2)) = q11EdgeS001G009082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082E2AtanDown ^ 2) 5 q11EdgeS001G009082E2AtanP5 q11EdgeS001G009082E2AtanP6 q11EdgeS001G009082E2AtanP5_exact hBridge19
def q11EdgeS001G009082E2AtanSeries : QI := ⟨((-5032766691086950817621627837033449650502881128493299153605375909747613955301718518508501416949059734041009029280175998639369480662857300264030327754406795411521 : Rat) / (45045 * 2 ^ 520)), ((-5032766690946331653072023718081656464996938931321329352504803434237578444069132395292306943972058336611780136303876908683514307302215708048850124227940465770431 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G009082E2AtanShifted : QI := ⟨((3132245413037050716600223305116850019166488916754931440480987496653649577366839674950574890359005428661033548325357705907811541482894578178033920797452086643997072382368128399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3132245413050461205192259450284427428921938394777181726447142948295208291603934528326506369400405271333104012649345124119253295414633512453228314286900020400026906853534098033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS001G009082E2AtanPositive : QI := ⟨((20029127565410035724780709177580971028007494419154744831440639378377408862580767124282099578299482080153572813348507970290975920045098582953875457691714923743458012878611914127 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20029127565423446213446470262714889293030315962123794719312594150500972503538999407495976230770406205488001728326905564881848519320100488928374946841717561264531439112409604721 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS001G009082E2AtanValue : QI := ⟨((373385496523 : Rat) / 274877906944), ((746770993047 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_3102785d025aab32 : q11EdgeS001G009082E2AtanSeries.lo = N3.frac (-5032766691086950817621627837033449650502881128493299153605375909747613955301718518508501416949059734041009029280175998639369480662857300264030327754406795411521) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G009082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_55e55841b134f6e2 : q11EdgeS001G009082E2AtanSeries.hi = N3.frac (-5032766690946331653072023718081656464996938931321329352504803434237578444069132395292306943972058336611780136303876908683514307302215708048850124227940465770431) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G009082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082E2AtanSeries_exact : atser q11EdgeS001G009082E2AtanRatio = q11EdgeS001G009082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G009082E2AtanRatio q11EdgeS001G009082E2AtanDown q11EdgeS001G009082E2AtanUp q11EdgeS001G009082E2AtanH0 q11EdgeS001G009082E2AtanP6 q11EdgeS001G009082E2AtanSeries
    q11EdgeS001G009082E2AtanDown_exact q11EdgeS001G009082E2AtanUp_exact q11EdgeS001G009082E2AtanH0_exact q11EdgeS001G009082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082E2AtanDown = N3.frac (-35802694489) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G009082E2AtanUp = N3.frac (-4475336811) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G009082E2AtanH0 = N3.frac (8944335472698136547788593744336444586552689930493042378765143813896166086356557308444107080120117901256119102892520808325173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5e3e622d71a1e24b
  have hBridge7 : q11EdgeS001G009082E2AtanP6 = N3.frac (4435969498976376694709026556893090850860708003535466233529911070197462362482963280937894556273464765097533244752546035988802721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_47c58eb775e89a0a
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-35802694489 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35802694488 rfl
  have hBridge11 : q11EdgeS001G009082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-35802694489 : Int) * (8944335472698136547788593744336444586552689930493042378765143813896166086356557308444107080120117901256119102892520808325173 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-320231310336136783340080170387414299560823875282589041427058265051072707158226612436044505721942426641332701582657678703541496687071597 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G009082E2AtanDown * q11EdgeS001G009082E2AtanH0) = N3.frac (-320231310336136783340080170387414299560823875282589041427058265051072707158226612436044505721942426641332701582657678703541496687071597) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS001G009082E2AtanDown) = N3.frac (35802694489) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-35802694489) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (35802694489 : Int) * (4435969498976376694709026556893090850860708003535466233529911070197462362482963280937894556273464765097533244752546035988802721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (158819660734373613028846900567030908768286991344817429435246934089618777867053709814824516181155077322293133049396268131415102844854904569 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS001G009082E2AtanDown) * q11EdgeS001G009082E2AtanP6) = N3.frac (158819660734373613028846900567030908768286991344817429435246934089618777867053709814824516181155077322293133049396268131415102844854904569) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (158819660734373613028846900567030908768286991344817429435246934089618777867053709814824516181155077322293133049396268131415102844854904569 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (158819660734373613028846900567030908768286991344817429435246934089618777867053709814824516181155077322293133049396268131415102844854904569 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS001G009082E2AtanDown) * q11EdgeS001G009082E2AtanP6) / (13 : Rat)) = N3.frac (158819660734373613028846900567030908768286991344817429435246934089618777867053709814824516181155077322293133049396268131415102844854904569) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-320231310336136783340080170387414299560823875282589041427058265051072707158226612436044505721942426641332701582657678703541496687071597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (158819660734373613028846900567030908768286991344817429435246934089618777867053709814824516181155077322293133049396268131415102844854904569 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-5032766691086950817621627837033449650502881128493299153605375909747613955301718518508501416949059734041009029280175998639369480662857300264030327754406795411521 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS001G009082E2AtanDown * q11EdgeS001G009082E2AtanH0) - (((-q11EdgeS001G009082E2AtanDown) * q11EdgeS001G009082E2AtanP6) / (13 : Rat))) = N3.frac (-5032766691086950817621627837033449650502881128493299153605375909747613955301718518508501416949059734041009029280175998639369480662857300264030327754406795411521) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-320231310336136783340080170387414299560823875282589041427058265051072707158226612436044505721942426641332701582657678703541496687071597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (158819660734373613028846900567030908768286991344817429435246934089618777867053709814824516181155077322293133049396268131415102844854904569 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-5032766691086950816521007588144240512212972107563774955841147059728029169315457265267443286330377525024275132144771312795878068630541162113323665039562306748351 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS001G009082E2AtanDown * q11EdgeS001G009082E2AtanH0) + (((-q11EdgeS001G009082E2AtanDown) * q11EdgeS001G009082E2AtanP6) / (13 : Rat))) = N3.frac (-5032766691086950816521007588144240512212972107563774955841147059728029169315457265267443286330377525024275132144771312795878068630541162113323665039562306748351) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-4475336811 : Int) * 1099511627776 - (-35802694489 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS001G009082E2AtanUp - q11EdgeS001G009082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-5032766691086950816521007588144240512212972107563774955841147059728029169315457265267443286330377525024275132144771312795878068630541162113323665039562306748351 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-5032766690946331653072023718081656464996938931321329352504803434237578444069132395292306943972058336611780136303876908683514307302215708048850124227940465770431 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS001G009082E2AtanDown * q11EdgeS001G009082E2AtanH0) + (((-q11EdgeS001G009082E2AtanDown) * q11EdgeS001G009082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G009082E2AtanUp - q11EdgeS001G009082E2AtanDown)) = N3.frac (-5032766690946331653072023718081656464996938931321329352504803434237578444069132395292306943972058336611780136303876908683514307302215708048850124227940465770431) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS001G009082E2AtanSeries.lo = N3.frac (-5032766691086950817621627837033449650502881128493299153605375909747613955301718518508501416949059734041009029280175998639369480662857300264030327754406795411521) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3102785d025aab32
  have hBridge53 : q11EdgeS001G009082E2AtanSeries.hi = N3.frac (-5032766690946331653072023718081656464996938931321329352504803434237578444069132395292306943972058336611780136303876908683514307302215708048850124227940465770431) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_55e55841b134f6e2
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-5032766691086950817621627837033449650502881128493299153605375909747613955301718518508501416949059734041009029280175998639369480662857300264030327754406795411521 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-5032766691086950817621627837033449650502881128493299153605375909747613955301718518508501416949059734041009029280175998639369480662857300264030327754406795411521 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS001G009082E2AtanDown * q11EdgeS001G009082E2AtanH0) - (((-q11EdgeS001G009082E2AtanDown) * q11EdgeS001G009082E2AtanP6) / (13 : Rat))) = q11EdgeS001G009082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-5032766690946331653072023718081656464996938931321329352504803434237578444069132395292306943972058336611780136303876908683514307302215708048850124227940465770431 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-5032766690946331653072023718081656464996938931321329352504803434237578444069132395292306943972058336611780136303876908683514307302215708048850124227940465770431 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS001G009082E2AtanDown * q11EdgeS001G009082E2AtanH0) + (((-q11EdgeS001G009082E2AtanDown) * q11EdgeS001G009082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G009082E2AtanUp - q11EdgeS001G009082E2AtanDown)) = q11EdgeS001G009082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_d45b59693492413e : q11EdgeS001G009082E2AtanShifted.lo = N3.frac (3132245413037050716600223305116850019166488916754931440480987496653649577366839674950574890359005428661033548325357705907811541482894578178033920797452086643997072382368128399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G009082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e520a7dd016460df : q11EdgeS001G009082E2AtanShifted.hi = N3.frac (3132245413050461205192259450284427428921938394777181726447142948295208291603934528326506369400405271333104012649345124119253295414633512453228314286900020400026906853534098033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G009082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082E2AtanShifted_exact : atanS q11EdgeS001G009082E2AtanReduced = q11EdgeS001G009082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G009082E2AtanReduced q11EdgeS001G009082E2AtanRatio q11EdgeS001G009082E2AtanIndex q11EdgeS001G009082E2AtanSeries q11EdgeS001G009082E2AtanShifted
    q11EdgeS001G009082E2AtanIndex_exact q11EdgeS001G009082E2AtanRatio_exact q11EdgeS001G009082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS001G009082E2AtanSeries.lo = N3.frac (-5032766691086950817621627837033449650502881128493299153605375909747613955301718518508501416949059734041009029280175998639369480662857300264030327754406795411521) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3102785d025aab32
  have hBridge9 : q11EdgeS001G009082E2AtanSeries.hi = N3.frac (-5032766690946331653072023718081656464996938931321329352504803434237578444069132395292306943972058336611780136303876908683514307302215708048850124227940465770431) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_55e55841b134f6e2
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-5032766691086950817621627837033449650502881128493299153605375909747613955301718518508501416949059734041009029280175998639369480662857300264030327754406795411521 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3132245413037050716600223305116850019166488916754931440480987496653649577366839674950574890359005428661033548325357705907811541482894578178033920797452086643997072382368128399 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS001G009082E2AtanSeries.lo) = N3.frac (3132245413037050716600223305116850019166488916754931440480987496653649577366839674950574890359005428661033548325357705907811541482894578178033920797452086643997072382368128399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-5032766690946331653072023718081656464996938931321329352504803434237578444069132395292306943972058336611780136303876908683514307302215708048850124227940465770431 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3132245413050461205192259450284427428921938394777181726447142948295208291603934528326506369400405271333104012649345124119253295414633512453228314286900020400026906853534098033 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS001G009082E2AtanSeries.hi) = N3.frac (3132245413050461205192259450284427428921938394777181726447142948295208291603934528326506369400405271333104012649345124119253295414633512453228314286900020400026906853534098033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS001G009082E2AtanShifted.lo = N3.frac (3132245413037050716600223305116850019166488916754931440480987496653649577366839674950574890359005428661033548325357705907811541482894578178033920797452086643997072382368128399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d45b59693492413e
  have hBridge21 : q11EdgeS001G009082E2AtanShifted.hi = N3.frac (3132245413050461205192259450284427428921938394777181726447142948295208291603934528326506369400405271333104012649345124119253295414633512453228314286900020400026906853534098033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e520a7dd016460df
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3132245413037050716600223305116850019166488916754931440480987496653649577366839674950574890359005428661033548325357705907811541482894578178033920797452086643997072382368128399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3132245413037050716600223305116850019166488916754931440480987496653649577366839674950574890359005428661033548325357705907811541482894578178033920797452086643997072382368128399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS001G009082E2AtanSeries.lo) = q11EdgeS001G009082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3132245413050461205192259450284427428921938394777181726447142948295208291603934528326506369400405271333104012649345124119253295414633512453228314286900020400026906853534098033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3132245413050461205192259450284427428921938394777181726447142948295208291603934528326506369400405271333104012649345124119253295414633512453228314286900020400026906853534098033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS001G009082E2AtanSeries.hi) = q11EdgeS001G009082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS001G009082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_abba164b61d78a70 : q11EdgeS001G009082E2AtanPositive.lo = N3.frac (20029127565410035724780709177580971028007494419154744831440639378377408862580767124282099578299482080153572813348507970290975920045098582953875457691714923743458012878611914127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G009082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8f52e664941f93f6 : q11EdgeS001G009082E2AtanPositive.hi = N3.frac (20029127565423446213446470262714889293030315962123794719312594150500972503538999407495976230770406205488001728326905564881848519320100488928374946841717561264531439112409604721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G009082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082E2AtanPositive_exact : atanP q11EdgeS001G009082E2AtanMagnitude = q11EdgeS001G009082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G009082E2AtanMagnitude q11EdgeS001G009082E2AtanReduced q11EdgeS001G009082E2AtanShifted q11EdgeS001G009082E2AtanPositive
    q11EdgeS001G009082E2AtanReduced_exact q11EdgeS001G009082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082E2AtanMagnitude = N3.frac (2016488400228163950521) (434919971650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (434919971650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434919971649999999999 rfl
  have hInt7 : (1 : Int) * 434919971650000000000 < (2016488400228163950521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1581568428578163950520 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G009082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G009082E2AtanShifted.lo = N3.frac (3132245413037050716600223305116850019166488916754931440480987496653649577366839674950574890359005428661033548325357705907811541482894578178033920797452086643997072382368128399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d45b59693492413e
  have hBridge24 : q11EdgeS001G009082E2AtanShifted.hi = N3.frac (3132245413050461205192259450284427428921938394777181726447142948295208291603934528326506369400405271333104012649345124119253295414633512453228314286900020400026906853534098033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e520a7dd016460df
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3132245413050461205192259450284427428921938394777181726447142948295208291603934528326506369400405271333104012649345124119253295414633512453228314286900020400026906853534098033 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20029127565410035724780709177580971028007494419154744831440639378377408862580767124282099578299482080153572813348507970290975920045098582953875457691714923743458012878611914127 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G009082E2AtanShifted.hi) = N3.frac (20029127565410035724780709177580971028007494419154744831440639378377408862580767124282099578299482080153572813348507970290975920045098582953875457691714923743458012878611914127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3132245413037050716600223305116850019166488916754931440480987496653649577366839674950574890359005428661033548325357705907811541482894578178033920797452086643997072382368128399 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20029127565423446213446470262714889293030315962123794719312594150500972503538999407495976230770406205488001728326905564881848519320100488928374946841717561264531439112409604721 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G009082E2AtanShifted.lo) = N3.frac (20029127565423446213446470262714889293030315962123794719312594150500972503538999407495976230770406205488001728326905564881848519320100488928374946841717561264531439112409604721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G009082E2AtanPositive.lo = N3.frac (20029127565410035724780709177580971028007494419154744831440639378377408862580767124282099578299482080153572813348507970290975920045098582953875457691714923743458012878611914127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_abba164b61d78a70
  have hBridge46 : q11EdgeS001G009082E2AtanPositive.hi = N3.frac (20029127565423446213446470262714889293030315962123794719312594150500972503538999407495976230770406205488001728326905564881848519320100488928374946841717561264531439112409604721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8f52e664941f93f6
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20029127565410035724780709177580971028007494419154744831440639378377408862580767124282099578299482080153572813348507970290975920045098582953875457691714923743458012878611914127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20029127565410035724780709177580971028007494419154744831440639378377408862580767124282099578299482080153572813348507970290975920045098582953875457691714923743458012878611914127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G009082E2AtanShifted.hi) = q11EdgeS001G009082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20029127565423446213446470262714889293030315962123794719312594150500972503538999407495976230770406205488001728326905564881848519320100488928374946841717561264531439112409604721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20029127565423446213446470262714889293030315962123794719312594150500972503538999407495976230770406205488001728326905564881848519320100488928374946841717561264531439112409604721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G009082E2AtanShifted.lo) = q11EdgeS001G009082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G009082E2AtanValue_exact : atanI q11EdgeS001G009082E2AtanArgument = q11EdgeS001G009082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G009082E2AtanArgument q11EdgeS001G009082E2AtanMagnitude q11EdgeS001G009082E2AtanPositive q11EdgeS001G009082E2AtanValue
    q11EdgeS001G009082E2AtanMagnitude_exact q11EdgeS001G009082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082E2AtanArgument = N3.frac (2016488400228163950521) (434919971650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (434919971650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434919971649999999999 rfl
  have hInt7 : (0 : Int) * 434919971650000000000 ≤ (2016488400228163950521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2016488400228163950521 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G009082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G009082E2AtanPositive.lo = N3.frac (20029127565410035724780709177580971028007494419154744831440639378377408862580767124282099578299482080153572813348507970290975920045098582953875457691714923743458012878611914127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_abba164b61d78a70
  have hBridge10 : q11EdgeS001G009082E2AtanPositive.hi = N3.frac (20029127565423446213446470262714889293030315962123794719312594150500972503538999407495976230770406205488001728326905564881848519320100488928374946841717561264531439112409604721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8f52e664941f93f6
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1493541986092 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (20029127565410035724780709177580971028007494419154744831440639378377408862580767124282099578299482080153572813348507970290975920045098582953875457691714923743458012878611914127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8702571465390775253257351146723193636538523407916466548962390533851133434109434913436318257163241958264170871116624388220985542823337990548185122452253507272957197164899991552 rfl
  have hInt13 : (20029127565410035724780709177580971028007494419154744831440639378377408862580767124282099578299482080153572813348507970290975920045098582953875457691714923743458012878611914127 : Int) * 1099511627776 < ((1493541986092 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6042416527877395800217061842636726744621340688484518795265095433737901251795421619035371873718793317621998197535969951640033589287602762460533230074090684727042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS001G009082E2AtanPositive.lo) = N3.frac (1493541986092) 1099511627776 := root129_rdn_cert (1493541986092 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1493541986094 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (20029127565423446213446470262714889293030315962123794719312594150500972503538999407495976230770406205488001728326905564881848519320100488928374946841717561264531439112409604721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8702571694285173313293524681543553753638629513758753361365511642177300892207137290552265683728183365637448907197294429453469514236830099739317385414645696413317128443444330495 rfl
  have hInt17 : (20029127565423446213446470262714889293030315962123794719312594150500972503538999407495976230770406205488001728326905564881848519320100488928374946841717561264531439112409604721 : Int) * 1099511627776 ≤ (1493541986094 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6042416298982997740180888307816366627521234582642231982861974325411733793697719241919424447153851910248720161455299910407549617874110653269400967111698495586682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS001G009082E2AtanPositive.hi) = N3.frac (1493541986094) 1099511627776 := root129_rup_cert (1493541986094 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G009082E2AtanValue.lo = N3.frac (373385496523) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G009082E2AtanValue.hi = N3.frac (746770993047) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1493541986092 : Int) * 274877906944 = (373385496523 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G009082E2AtanPositive.lo) = q11EdgeS001G009082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1493541986094 : Int) * 549755813888 = (746770993047 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G009082E2AtanPositive.hi) = q11EdgeS001G009082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G009082E2 : EV := ⟨⟨((-352863324885 : Rat) / 549755813888), ((-176431662337 : Rat) / 274877906944)⟩, ⟨((-243758304573 : Rat) / 274877906944), ((-975033217245 : Rat) / 1099511627776)⟩, ⟨((373385496523 : Rat) / 274877906944), ((746770993047 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G009082E2AtU_exact : edge q11EdgeS001G009082E2U q11EdgeS001G009082Y = q11EdgeS001G009082E2 := by
  refine q11Edge082_exact q11EdgeS001G009082E2U q11EdgeS001G009082Y q11EdgeS001G009082E2LogArgument q11EdgeS001G009082E2AtanArgument q11EdgeS001G009082E2LogValue q11EdgeS001G009082E2AtanValue q11EdgeS001G009082E2
    q11EdgeS001G009082E2LogArgument_exact q11EdgeS001G009082E2AtanArgument_exact q11EdgeS001G009082E2LogValue_exact q11EdgeS001G009082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082E2U = N3.frac (2016488400228163950521) (5007214026496063645000) := rfl
  have hBridge5 : q11EdgeS001G009082Y = N3.frac (86983994330000000) (1001442805299212729) := rfl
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
  have hInt17 : 0 < (5007214026496063645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5007214026496063644999 rfl
  have hInt18 : (0 : Int) * 5007214026496063645000 ≤ (2016488400228163950521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2016488400228163950521 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G009082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001442805299212729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001442805299212728 rfl
  have hInt22 : (0 : Int) * 1001442805299212729 ≤ (86983994330000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86983994330000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G009082E2LogValue.lo = N3.frac (-243758304573) (137438953472) := rfl
  have hBridge25 : q11EdgeS001G009082E2LogValue.hi = N3.frac (-975033217245) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-243758304573 : Int) * (274877906944 : Int) = (-243758304573 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082E2LogValue.lo) = N3.frac (-243758304573) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-975033217245 : Int) * (1099511627776 : Int) = (-975033217245 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082E2LogValue.hi) = N3.frac (-975033217245) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G009082E2AtanValue.lo = N3.frac (373385496523) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G009082E2AtanValue.hi = N3.frac (746770993047) (549755813888) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-243758304573 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-518636211517 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082E2LogValue.lo) - (1 : Rat)) = N3.frac (-518636211517) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1376372511223876532992611450880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2016488400228163950521 : Int) * (-518636211517 : Int) * (1376372511223876532992611450880000 : Int) = (-1045823904462310989702963678350357 : Int) * 5007214026496063645000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS001G009082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082E2LogValue.lo) - (1 : Rat))) = N3.frac (-1045823904462310989702963678350357) (1376372511223876532992611450880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2150582048787307082800955392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (86983994330000000 : Int) * (373385496523 : Int) * (2150582048787307082800955392 : Int) = (253738764941100521207734375 : Int) * 1001442805299212729 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G009082Y * q11EdgeS001G009082E2AtanValue.lo) = N3.frac (253738764941100521207734375) (2150582048787307082800955392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1376372511223876532992611450880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2150582048787307082800955392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1376372511223876532992611450880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1045823904462310989702963678350357 : Int) * 2150582048787307082800955392 + (253738764941100521207734375 : Int) * 1376372511223876532992611450880000) * (1376372511223876532992611450880000 : Int) = (-883431094900006656130013678350357 : Int) * 1376372511223876532992611450880000 * 2150582048787307082800955392 := rfl
  have hBridge57 : ((q11EdgeS001G009082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082E2AtanValue.lo)) = N3.frac (-883431094900006656130013678350357) (1376372511223876532992611450880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-975033217245 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2074544845021 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082E2LogValue.hi) - (1 : Rat)) = N3.frac (-2074544845021) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5505490044895506131970445803520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2016488400228163950521 : Int) * (-2074544845021 : Int) * (5505490044895506131970445803520000 : Int) = (-4183295615737980603772967057205941 : Int) * 5007214026496063645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G009082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082E2LogValue.hi) - (1 : Rat))) = N3.frac (-4183295615737980603772967057205941) (5505490044895506131970445803520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4301164097574614165601910784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (86983994330000000 : Int) * (746770993047 : Int) * (4301164097574614165601910784 : Int) = (507477529882880604871171875 : Int) * 1001442805299212729 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G009082Y * q11EdgeS001G009082E2AtanValue.hi) = N3.frac (507477529882880604871171875) (4301164097574614165601910784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5505490044895506131970445803520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4301164097574614165601910784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5505490044895506131970445803520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4183295615737980603772967057205941 : Int) * 4301164097574614165601910784 + (507477529882880604871171875 : Int) * 5505490044895506131970445803520000) * (5505490044895506131970445803520000 : Int) = (-3533724377487893429537867057205941 : Int) * 5505490044895506131970445803520000 * 4301164097574614165601910784 := rfl
  have hBridge77 : ((q11EdgeS001G009082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082E2AtanValue.hi)) = N3.frac (-3533724377487893429537867057205941) (5505490044895506131970445803520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1376372511223876532992611450880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-705726649770 : Int) * 1376372511223876532992611450880000 ≤ (-883431094900006656130013678350357 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 107857626252523220735002796883968 rfl
  have hInt80 : (-883431094900006656130013678350357 : Int) * 1099511627776 < ((-705726649770 : Int)+1) * 1376372511223876532992611450880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1268514884971353312257608653996031 rfl
  have hBridge81 : (rdn ((q11EdgeS001G009082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082E2AtanValue.lo))) = N3.frac (-705726649770) 1099511627776 := root129_rdn_cert (-705726649770 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5505490044895506131970445803520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-705726649348 : Int)-1) * 5505490044895506131970445803520000 < (-3533724377487893429537867057205941 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4935128898590756512376490540662783 rfl
  have hInt84 : (-3533724377487893429537867057205941 : Int) * 1099511627776 ≤ (-705726649348 : Int) * 5505490044895506131970445803520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 570361146304749619593955262857216 rfl
  have hBridge85 : (rup ((q11EdgeS001G009082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082E2AtanValue.hi))) = N3.frac (-705726649348) 1099511627776 := root129_rup_cert (-705726649348 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G009082E2.g.lo = N3.frac (-352863324885) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-705726649770 : Int) * 549755813888 = (-352863324885 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G009082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082E2AtanValue.lo))) = q11EdgeS001G009082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G009082E2.g.hi = N3.frac (-176431662337) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-705726649348 : Int) * 274877906944 = (-176431662337 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G009082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082E2AtanValue.hi))) = q11EdgeS001G009082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G009082E2.l.lo = N3.frac (-243758304573) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-243758304573 : Int) * 274877906944 = (-243758304573 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082E2LogValue.lo) = q11EdgeS001G009082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G009082E2.l.hi = N3.frac (-975033217245) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-975033217245 : Int) * 1099511627776 = (-975033217245 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082E2LogValue.hi) = q11EdgeS001G009082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G009082E2.a.lo = N3.frac (373385496523) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (373385496523 : Int) * 274877906944 = (373385496523 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G009082E2AtanValue.lo = q11EdgeS001G009082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G009082E2.a.hi = N3.frac (746770993047) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (746770993047 : Int) * 549755813888 = (746770993047 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G009082E2AtanValue.hi = q11EdgeS001G009082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G009082E2_exact : edge (q11EdgeS001G009082X - 2) q11EdgeS001G009082Y = q11EdgeS001G009082E2 := by
  rw [q11EdgeS001G009082E2U_exact]
  exact q11EdgeS001G009082E2AtU_exact

end Li2Lean.P0.Q11Data
end
