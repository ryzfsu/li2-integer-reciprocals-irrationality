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
def q11EdgeS001G009082F00U : Rat := ((14534523466468323063021 : Rat) / 5007214026496063645000)
def q11EdgeS001G009082F00LogArgument : Rat := ((211441527779058395058237269192929371537646441 : Rat) / 25072192307138922358311448679890686025000000)
def q11EdgeS001G009082F00AtanArgument : Rat := ((14534523466468323063021 : Rat) / 434919971650000000000)
theorem q11EdgeS001G009082F00U_exact : q11EdgeS001G009082X + frequencyEdge 0 = q11EdgeS001G009082F00U := by
  have hBridge1 : q11EdgeS001G009082X = N3.frac (12030916453220291240521) (5007214026496063645000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030916453220291240521 : Int) * 2 + (1 : Int) * 5007214026496063645000) * (5007214026496063645000 : Int) = (14534523466468323063021 : Int) * 5007214026496063645000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G009082X + frequencyEdge 0) = N3.frac (14534523466468323063021) (5007214026496063645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G009082F00U = N3.frac (14534523466468323063021) (5007214026496063645000) := rfl
  have hInt9 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14534523466468323063021 : Int) * 5007214026496063645000 = (14534523466468323063021 : Int) * 5007214026496063645000 := rfl
  have hBridge12 : (q11EdgeS001G009082X + frequencyEdge 0) = q11EdgeS001G009082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G009082F00LogArgument_exact : q11EdgeS001G009082F00U ^ 2 + q11EdgeS001G009082Y ^ 2 = q11EdgeS001G009082F00LogArgument := by
  have hBridge1 : q11EdgeS001G009082F00U = N3.frac (14534523466468323063021) (5007214026496063645000) := rfl
  have hInt2 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14534523466468323063021 : Int) * (14534523466468323063021 : Int) * (25072192307138922358311448679890686025000000 : Int) = (211252372397318358254514769192929371537646441 : Int) * 5007214026496063645000 * 5007214026496063645000 := rfl
  have hBridge6 : (q11EdgeS001G009082F00U * q11EdgeS001G009082F00U) = N3.frac (211252372397318358254514769192929371537646441) (25072192307138922358311448679890686025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F00U ^ 2) = (q11EdgeS001G009082F00U * q11EdgeS001G009082F00U) := pow_two q11EdgeS001G009082F00U
  have hBridge8 : (q11EdgeS001G009082F00U ^ 2) = N3.frac (211252372397318358254514769192929371537646441) (25072192307138922358311448679890686025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((211252372397318358254514769192929371537646441 : Int) * 1002887692285556894332457947195627441 + (7566215269601472148900000000000000 : Int) * 25072192307138922358311448679890686025000000) * (25072192307138922358311448679890686025000000 : Int) = (211441527779058395058237269192929371537646441 : Int) * 25072192307138922358311448679890686025000000 * 1002887692285556894332457947195627441 := rfl
  have hBridge21 : ((q11EdgeS001G009082F00U ^ 2) + (q11EdgeS001G009082Y ^ 2)) = N3.frac (211441527779058395058237269192929371537646441) (25072192307138922358311448679890686025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G009082F00LogArgument = N3.frac (211441527779058395058237269192929371537646441) (25072192307138922358311448679890686025000000) := rfl
  have hInt23 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (211441527779058395058237269192929371537646441 : Int) * 25072192307138922358311448679890686025000000 = (211441527779058395058237269192929371537646441 : Int) * 25072192307138922358311448679890686025000000 := rfl
  have hBridge26 : ((q11EdgeS001G009082F00U ^ 2) + (q11EdgeS001G009082Y ^ 2)) = q11EdgeS001G009082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G009082F00AtanArgument_exact : q11EdgeS001G009082F00U / q11EdgeS001G009082Y = q11EdgeS001G009082F00AtanArgument := by
  have hBridge1 : q11EdgeS001G009082F00U = N3.frac (14534523466468323063021) (5007214026496063645000) := rfl
  have hBridge2 : q11EdgeS001G009082Y = N3.frac (86983994330000000) (1001442805299212729) := rfl
  have hInt3 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (86983994330000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14534523466468323063021 : Int) * 1001442805299212729 * (434919971650000000000 : Int) = (14534523466468323063021 : Int) * 5007214026496063645000 * (86983994330000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G009082F00U / q11EdgeS001G009082Y) = N3.frac (14534523466468323063021) (434919971650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G009082F00AtanArgument = N3.frac (14534523466468323063021) (434919971650000000000) := rfl
  have hInt10 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14534523466468323063021 : Int) * 434919971650000000000 = (14534523466468323063021 : Int) * 434919971650000000000 := rfl
  have hBridge13 : (q11EdgeS001G009082F00U / q11EdgeS001G009082Y) = q11EdgeS001G009082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G009082F00LogK : Int := 3
def q11EdgeS001G009082F00LogDown : Rat := ((1159065068681 : Rat) / 1099511627776)
def q11EdgeS001G009082F00LogUp : Rat := ((579532534341 : Rat) / 549755813888)
def q11EdgeS001G009082F00LogY : Rat := ((59553440905 : Rat) / 2258576696457)
theorem q11EdgeS001G009082F00LogK_exact : logRed q11EdgeS001G009082F00LogArgument = q11EdgeS001G009082F00LogK := by
  have hBridge1 : q11EdgeS001G009082F00LogArgument = N3.frac (211441527779058395058237269192929371537646441) (25072192307138922358311448679890686025000000) := rfl
  have hInt2 : (25072192307138922358311448679890686025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-12108573579892155762570687541199756064396839 : Int) * 211441527779058395058237269192929371537646441 + (102115334215450571779398280133094551623016172 : Int) * 25072192307138922358311448679890686025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G009082F00LogArgument.num = (211441527779058395058237269192929371537646441 : Int) ∧ q11EdgeS001G009082F00LogArgument.den = (25072192307138922358311448679890686025000000 : Nat) := N3.canonical hInt2 (-12108573579892155762570687541199756064396839) (102115334215450571779398280133094551623016172) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 211441527779058395058237269192929371537646441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (211441527779058395058237269192929371537646441 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 211441527779058395058237269192929371537646441 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25072192307138922358311448679890686025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25072192307138922358311448679890686025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25072192307138922358311448679890686025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (200577538457111378866491589439125488200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (211441527779058395058237269192929371537646441 : Int) * 1 * (200577538457111378866491589439125488200000000 : Int) = (211441527779058395058237269192929371537646441 : Int) * 25072192307138922358311448679890686025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS001G009082F00LogArgument / pow2z (3 : Int)) = N3.frac (211441527779058395058237269192929371537646441) (200577538457111378866491589439125488200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (200577538457111378866491589439125488200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200577538457111378866491589439125488199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (211441527779058395058237269192929371537646441 : Int) * 3 ≤ (4 : Int) * 200577538457111378866491589439125488200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 167985570491270330291254550177713838187060677 rfl
  have hBridge42 : (q11EdgeS001G009082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (200577538457111378866491589439125488200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200577538457111378866491589439125488199999999 rfl
  have hInt45 : (2 : Int) * 200577538457111378866491589439125488200000000 ≤ (211441527779058395058237269192929371537646441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 233169506422952427441728628700537138212939323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G009082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS001G009082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G009082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 211441527779058395058237269192929371537646441 : Int) - (Nat.log2 25072192307138922358311448679890686025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G009082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS001G009082F00LogDown_exact : rdn (q11EdgeS001G009082F00LogArgument / pow2z q11EdgeS001G009082F00LogK) = q11EdgeS001G009082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G009082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G009082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G009082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082F00LogArgument = N3.frac (211441527779058395058237269192929371537646441) (25072192307138922358311448679890686025000000) := rfl
  have hInt10 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200577538457111378866491589439125488200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211441527779058395058237269192929371537646441 : Int) * 1 * (200577538457111378866491589439125488200000000 : Int) = (211441527779058395058237269192929371537646441 : Int) * 25072192307138922358311448679890686025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082F00LogArgument / pow2z q11EdgeS001G009082F00LogK) = N3.frac (211441527779058395058237269192929371537646441) (200577538457111378866491589439125488200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200577538457111378866491589439125488200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1159065068681 : Int) * 200577538457111378866491589439125488200000000 ≤ (211441527779058395058237269192929371537646441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139098916283848124778032840047667343683145216 rfl
  have hInt18 : (211441527779058395058237269192929371537646441 : Int) * 1099511627776 < ((1159065068681 : Int)+1) * 200577538457111378866491589439125488200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61478622173263254088458749391458144516854783 rfl
  have hBridge19 : (rdn (q11EdgeS001G009082F00LogArgument / pow2z q11EdgeS001G009082F00LogK)) = N3.frac (1159065068681) 1099511627776 := root129_rdn_cert (1159065068681 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G009082F00LogDown = N3.frac (1159065068681) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1159065068681 : Int) * 1099511627776 = (1159065068681 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G009082F00LogArgument / pow2z q11EdgeS001G009082F00LogK)) = q11EdgeS001G009082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G009082F00LogUp_exact : rup (q11EdgeS001G009082F00LogArgument / pow2z q11EdgeS001G009082F00LogK) = q11EdgeS001G009082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G009082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G009082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G009082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082F00LogArgument = N3.frac (211441527779058395058237269192929371537646441) (25072192307138922358311448679890686025000000) := rfl
  have hInt10 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200577538457111378866491589439125488200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211441527779058395058237269192929371537646441 : Int) * 1 * (200577538457111378866491589439125488200000000 : Int) = (211441527779058395058237269192929371537646441 : Int) * 25072192307138922358311448679890686025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082F00LogArgument / pow2z q11EdgeS001G009082F00LogK) = N3.frac (211441527779058395058237269192929371537646441) (200577538457111378866491589439125488200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200577538457111378866491589439125488200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1159065068682 : Int)-1) * 200577538457111378866491589439125488200000000 < (211441527779058395058237269192929371537646441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 139098916283848124778032840047667343683145215 rfl
  have hInt18 : (211441527779058395058237269192929371537646441 : Int) * 1099511627776 ≤ (1159065068682 : Int) * 200577538457111378866491589439125488200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61478622173263254088458749391458144516854784 rfl
  have hBridge19 : (rup (q11EdgeS001G009082F00LogArgument / pow2z q11EdgeS001G009082F00LogK)) = N3.frac (1159065068682) 1099511627776 := root129_rup_cert (1159065068682 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G009082F00LogUp = N3.frac (579532534341) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1159065068682 : Int) * 549755813888 = (579532534341 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G009082F00LogArgument / pow2z q11EdgeS001G009082F00LogK)) = q11EdgeS001G009082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G009082F00LogY_exact : logCoordinate q11EdgeS001G009082F00LogDown = q11EdgeS001G009082F00LogY := by
  have hBridge1 : q11EdgeS001G009082F00LogDown = N3.frac (1159065068681) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1159065068681 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (59553440905 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G009082F00LogDown - (1 : Rat)) = N3.frac (59553440905) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1159065068681 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2258576696457 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G009082F00LogDown + (1 : Rat)) = N3.frac (2258576696457) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2258576696457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2258576696457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (59553440905 : Int) * 1099511627776 * (2258576696457 : Int) = (59553440905 : Int) * 1099511627776 * (2258576696457 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G009082F00LogDown - (1 : Rat)) / (q11EdgeS001G009082F00LogDown + (1 : Rat))) = N3.frac (59553440905) (2258576696457) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G009082F00LogDown = ((q11EdgeS001G009082F00LogDown - (1 : Rat)) / (q11EdgeS001G009082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G009082F00LogDown = N3.frac (59553440905) (2258576696457) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G009082F00LogY = N3.frac (59553440905) (2258576696457) := rfl
  have hInt23 : (2258576696457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2258576696457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59553440905 : Int) * 2258576696457 = (59553440905 : Int) * 2258576696457 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G009082F00LogDown = q11EdgeS001G009082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G009082F00LogH0 : Rat := ((38005092385490409003326037007270331374891423238660010065172756839108087832113827549645000728574251431638960216544378088116164 : Rat) / 37996283010206099346365284507801561665397662981020001885022883648420586898795412112240451312533459853371884767308879303431739)
def q11EdgeS001G009082F00LogH1 : Rat := ((2483884473537486321573333952240733730402692070342177803387928103566304845931613769602192553176848057 : Rat) / 7448544694580745728911542040133465488545203722293198986214502204518856206556355980302119705693809611)
def q11EdgeS001G009082F00LogH2 : Rat := ((1460889880278538356604968783793380387477541482520830145690181751071074645664 : Rat) / 7300821774101481479690317330155361293376484469502966703120137958341759882695)
def q11EdgeS001G009082F00LogH3 : Rat := ((286396016495145333405727753255643936697845521897111 : Rat) / 2003687997263801035988770803881595830477169622093677)
def q11EdgeS001G009082F00LogH4 : Rat := ((6238308349164155402761396 : Rat) / 56112855631564770679881339)
def q11EdgeS001G009082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G009082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G009082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G009082F00LogP1 : Rat := ((3546612323625327219025 : Rat) / 5101168693778615516352849)
def q11EdgeS001G009082F00LogP2 : Rat := ((12578458974091042771193804221003540321950625 : Rat) / 26021922042387026441412607842618127668534670416801)
def q11EdgeS001G009082F00LogP3 : Rat := ((44610917609726882786124421774733522505287924386756712494610640625 : Rat) / 132742214074572390539823951457370205334117899445508485511275235606213816049)
def q11EdgeS001G009082F00LogP4 : Rat := ((158217630162891488200689359579948769484482253931837523150039222691055764077204937890625 : Rat) / 677140426780067793537412912739405953504109429299381726019500200410805109686941452754738155063073601)
def q11EdgeS001G009082F00LogP5 : Rat := ((561136596950505240034860871850605087876388725243172232380886715388997679701466333810935310378017380869140625 : Rat) / 3454207546382372667851389500709232878672514816456363807729353058947326081708673828385495573866678168488353160664443573039249)
def q11EdgeS001G009082F00LogP6 : Rat := ((1990133969981840093047922255015569462716023938550953715489650163409453853745396050793390358679160739071539421316935819472900390625 : Rat) / 17620495397419604452618814404183720117620896639013361887446782419556609877606592091334907051867659563833279743415836194306799418893683798690809970401)
theorem q11EdgeS001G009082F00LogH6_exact : hsum (q11EdgeS001G009082F00LogY ^ 2) 6 0 = q11EdgeS001G009082F00LogH6 := by
  have hBridge1 : q11EdgeS001G009082F00LogY = N3.frac (59553440905) (2258576696457) := rfl
  have hInt2 : (2258576696457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258576696457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5101168693778615516352849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59553440905 : Int) * (59553440905 : Int) * (5101168693778615516352849 : Int) = (3546612323625327219025 : Int) * 2258576696457 * 2258576696457 := rfl
  have hBridge6 : (q11EdgeS001G009082F00LogY * q11EdgeS001G009082F00LogY) = N3.frac (3546612323625327219025) (5101168693778615516352849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F00LogY ^ 2) = (q11EdgeS001G009082F00LogY * q11EdgeS001G009082F00LogY) := pow_two q11EdgeS001G009082F00LogY
  have hBridge8 : (q11EdgeS001G009082F00LogY ^ 2) = N3.frac (3546612323625327219025) (5101168693778615516352849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G009082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G009082F00LogH5_exact : hsum (q11EdgeS001G009082F00LogY ^ 2) 5 1 = q11EdgeS001G009082F00LogH5 := by
  have hBridge1 : q11EdgeS001G009082F00LogY = N3.frac (59553440905) (2258576696457) := rfl
  have hInt2 : (2258576696457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258576696457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5101168693778615516352849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59553440905 : Int) * (59553440905 : Int) * (5101168693778615516352849 : Int) = (3546612323625327219025 : Int) * 2258576696457 * 2258576696457 := rfl
  have hBridge6 : (q11EdgeS001G009082F00LogY * q11EdgeS001G009082F00LogY) = N3.frac (3546612323625327219025) (5101168693778615516352849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F00LogY ^ 2) = (q11EdgeS001G009082F00LogY * q11EdgeS001G009082F00LogY) := pow_two q11EdgeS001G009082F00LogY
  have hBridge8 : (q11EdgeS001G009082F00LogY ^ 2) = N3.frac (3546612323625327219025) (5101168693778615516352849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5101168693778615516352849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3546612323625327219025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5101168693778615516352849 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G009082F00LogY ^ 2) * q11EdgeS001G009082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G009082F00LogY ^ 2) * q11EdgeS001G009082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G009082F00LogY ^ 2) * q11EdgeS001G009082F00LogH6)) = q11EdgeS001G009082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082F00LogY ^ 2) 5 0 q11EdgeS001G009082F00LogH6 q11EdgeS001G009082F00LogH5 q11EdgeS001G009082F00LogH6_exact hBridge32
theorem q11EdgeS001G009082F00LogH4_exact : hsum (q11EdgeS001G009082F00LogY ^ 2) 4 2 = q11EdgeS001G009082F00LogH4 := by
  have hBridge1 : q11EdgeS001G009082F00LogY = N3.frac (59553440905) (2258576696457) := rfl
  have hInt2 : (2258576696457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258576696457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5101168693778615516352849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59553440905 : Int) * (59553440905 : Int) * (5101168693778615516352849 : Int) = (3546612323625327219025 : Int) * 2258576696457 * 2258576696457 := rfl
  have hBridge6 : (q11EdgeS001G009082F00LogY * q11EdgeS001G009082F00LogY) = N3.frac (3546612323625327219025) (5101168693778615516352849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F00LogY ^ 2) = (q11EdgeS001G009082F00LogY * q11EdgeS001G009082F00LogY) := pow_two q11EdgeS001G009082F00LogY
  have hBridge8 : (q11EdgeS001G009082F00LogY ^ 2) = N3.frac (3546612323625327219025) (5101168693778615516352849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082F00LogH4 = N3.frac (6238308349164155402761396) (56112855631564770679881339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5101168693778615516352849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56112855631564770679881339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3546612323625327219025 : Int) * (1 : Int) * (56112855631564770679881339 : Int) = (3546612323625327219025 : Int) * 5101168693778615516352849 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G009082F00LogY ^ 2) * q11EdgeS001G009082F00LogH5) = N3.frac (3546612323625327219025) (56112855631564770679881339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56112855631564770679881339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (56112855631564770679881339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56112855631564770679881339 + (3546612323625327219025 : Int) * 9) * (56112855631564770679881339 : Int) = (6238308349164155402761396 : Int) * 9 * 56112855631564770679881339 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G009082F00LogY ^ 2) * q11EdgeS001G009082F00LogH5)) = N3.frac (6238308349164155402761396) (56112855631564770679881339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56112855631564770679881339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56112855631564770679881339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6238308349164155402761396 : Int) * 56112855631564770679881339 = (6238308349164155402761396 : Int) * 56112855631564770679881339 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G009082F00LogY ^ 2) * q11EdgeS001G009082F00LogH5)) = q11EdgeS001G009082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082F00LogY ^ 2) 4 1 q11EdgeS001G009082F00LogH5 q11EdgeS001G009082F00LogH4 q11EdgeS001G009082F00LogH5_exact hBridge32
theorem q11EdgeS001G009082F00LogH3_exact : hsum (q11EdgeS001G009082F00LogY ^ 2) 3 3 = q11EdgeS001G009082F00LogH3 := by
  have hBridge1 : q11EdgeS001G009082F00LogY = N3.frac (59553440905) (2258576696457) := rfl
  have hInt2 : (2258576696457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258576696457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5101168693778615516352849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59553440905 : Int) * (59553440905 : Int) * (5101168693778615516352849 : Int) = (3546612323625327219025 : Int) * 2258576696457 * 2258576696457 := rfl
  have hBridge6 : (q11EdgeS001G009082F00LogY * q11EdgeS001G009082F00LogY) = N3.frac (3546612323625327219025) (5101168693778615516352849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F00LogY ^ 2) = (q11EdgeS001G009082F00LogY * q11EdgeS001G009082F00LogY) := pow_two q11EdgeS001G009082F00LogY
  have hBridge8 : (q11EdgeS001G009082F00LogY ^ 2) = N3.frac (3546612323625327219025) (5101168693778615516352849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082F00LogH3 = N3.frac (286396016495145333405727753255643936697845521897111) (2003687997263801035988770803881595830477169622093677) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082F00LogH4 = N3.frac (6238308349164155402761396) (56112855631564770679881339) := rfl
  have hInt19 : (5101168693778615516352849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (56112855631564770679881339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (286241142466257290855538686268799404353881374584811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3546612323625327219025 : Int) * (6238308349164155402761396 : Int) * (286241142466257290855538686268799404353881374584811 : Int) = (22124861269720364312723855263504620566306758900 : Int) * 5101168693778615516352849 * 56112855631564770679881339 := rfl
  have hBridge23 : ((q11EdgeS001G009082F00LogY ^ 2) * q11EdgeS001G009082F00LogH4) = N3.frac (22124861269720364312723855263504620566306758900) (286241142466257290855538686268799404353881374584811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (286241142466257290855538686268799404353881374584811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2003687997263801035988770803881595830477169622093677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 286241142466257290855538686268799404353881374584811 + (22124861269720364312723855263504620566306758900 : Int) * 7) * (2003687997263801035988770803881595830477169622093677 : Int) = (286396016495145333405727753255643936697845521897111 : Int) * 7 * 286241142466257290855538686268799404353881374584811 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G009082F00LogY ^ 2) * q11EdgeS001G009082F00LogH4)) = N3.frac (286396016495145333405727753255643936697845521897111) (2003687997263801035988770803881595830477169622093677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2003687997263801035988770803881595830477169622093677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2003687997263801035988770803881595830477169622093677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (286396016495145333405727753255643936697845521897111 : Int) * 2003687997263801035988770803881595830477169622093677 = (286396016495145333405727753255643936697845521897111 : Int) * 2003687997263801035988770803881595830477169622093677 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G009082F00LogY ^ 2) * q11EdgeS001G009082F00LogH4)) = q11EdgeS001G009082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082F00LogY ^ 2) 3 2 q11EdgeS001G009082F00LogH4 q11EdgeS001G009082F00LogH3 q11EdgeS001G009082F00LogH4_exact hBridge32
theorem q11EdgeS001G009082F00LogH2_exact : hsum (q11EdgeS001G009082F00LogY ^ 2) 2 4 = q11EdgeS001G009082F00LogH2 := by
  have hBridge1 : q11EdgeS001G009082F00LogY = N3.frac (59553440905) (2258576696457) := rfl
  have hInt2 : (2258576696457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258576696457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5101168693778615516352849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59553440905 : Int) * (59553440905 : Int) * (5101168693778615516352849 : Int) = (3546612323625327219025 : Int) * 2258576696457 * 2258576696457 := rfl
  have hBridge6 : (q11EdgeS001G009082F00LogY * q11EdgeS001G009082F00LogY) = N3.frac (3546612323625327219025) (5101168693778615516352849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F00LogY ^ 2) = (q11EdgeS001G009082F00LogY * q11EdgeS001G009082F00LogY) := pow_two q11EdgeS001G009082F00LogY
  have hBridge8 : (q11EdgeS001G009082F00LogY ^ 2) = N3.frac (3546612323625327219025) (5101168693778615516352849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082F00LogH2 = N3.frac (1460889880278538356604968783793380387477541482520830145690181751071074645664) (7300821774101481479690317330155361293376484469502966703120137958341759882695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082F00LogH3 = N3.frac (286396016495145333405727753255643936697845521897111) (2003687997263801035988770803881595830477169622093677) := rfl
  have hInt19 : (5101168693778615516352849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2003687997263801035988770803881595830477169622093677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1460164354820296295938063466031072258675296893900593340624027591668351976539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3546612323625327219025 : Int) * (286396016495145333405727753255643936697845521897111 : Int) * (1460164354820296295938063466031072258675296893900593340624027591668351976539 : Int) = (145105091648412133381063552461625760448917724047361013230831880544533825 : Int) * 5101168693778615516352849 * 2003687997263801035988770803881595830477169622093677 := rfl
  have hBridge23 : ((q11EdgeS001G009082F00LogY ^ 2) * q11EdgeS001G009082F00LogH3) = N3.frac (145105091648412133381063552461625760448917724047361013230831880544533825) (1460164354820296295938063466031072258675296893900593340624027591668351976539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1460164354820296295938063466031072258675296893900593340624027591668351976539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7300821774101481479690317330155361293376484469502966703120137958341759882695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1460164354820296295938063466031072258675296893900593340624027591668351976539 + (145105091648412133381063552461625760448917724047361013230831880544533825 : Int) * 5) * (7300821774101481479690317330155361293376484469502966703120137958341759882695 : Int) = (1460889880278538356604968783793380387477541482520830145690181751071074645664 : Int) * 5 * 1460164354820296295938063466031072258675296893900593340624027591668351976539 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G009082F00LogY ^ 2) * q11EdgeS001G009082F00LogH3)) = N3.frac (1460889880278538356604968783793380387477541482520830145690181751071074645664) (7300821774101481479690317330155361293376484469502966703120137958341759882695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7300821774101481479690317330155361293376484469502966703120137958341759882695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7300821774101481479690317330155361293376484469502966703120137958341759882695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1460889880278538356604968783793380387477541482520830145690181751071074645664 : Int) * 7300821774101481479690317330155361293376484469502966703120137958341759882695 = (1460889880278538356604968783793380387477541482520830145690181751071074645664 : Int) * 7300821774101481479690317330155361293376484469502966703120137958341759882695 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G009082F00LogY ^ 2) * q11EdgeS001G009082F00LogH3)) = q11EdgeS001G009082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082F00LogY ^ 2) 2 3 q11EdgeS001G009082F00LogH3 q11EdgeS001G009082F00LogH2 q11EdgeS001G009082F00LogH3_exact hBridge32
theorem q11EdgeS001G009082F00LogH1_exact : hsum (q11EdgeS001G009082F00LogY ^ 2) 1 5 = q11EdgeS001G009082F00LogH1 := by
  have hBridge1 : q11EdgeS001G009082F00LogY = N3.frac (59553440905) (2258576696457) := rfl
  have hInt2 : (2258576696457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258576696457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5101168693778615516352849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59553440905 : Int) * (59553440905 : Int) * (5101168693778615516352849 : Int) = (3546612323625327219025 : Int) * 2258576696457 * 2258576696457 := rfl
  have hBridge6 : (q11EdgeS001G009082F00LogY * q11EdgeS001G009082F00LogY) = N3.frac (3546612323625327219025) (5101168693778615516352849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F00LogY ^ 2) = (q11EdgeS001G009082F00LogY * q11EdgeS001G009082F00LogY) := pow_two q11EdgeS001G009082F00LogY
  have hBridge8 : (q11EdgeS001G009082F00LogY ^ 2) = N3.frac (3546612323625327219025) (5101168693778615516352849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082F00LogH1 = N3.frac (2483884473537486321573333952240733730402692070342177803387928103566304845931613769602192553176848057) (7448544694580745728911542040133465488545203722293198986214502204518856206556355980302119705693809611) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082F00LogH2 = N3.frac (1460889880278538356604968783793380387477541482520830145690181751071074645664) (7300821774101481479690317330155361293376484469502966703120137958341759882695) := rfl
  have hInt19 : (5101168693778615516352849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7300821774101481479690317330155361293376484469502966703120137958341759882695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7448544694580745728911542040133465488545203722293198986214502204518856206556355980302119705693809611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3546612323625327219025 : Int) * (1460889880278538356604968783793380387477541482520830145690181751071074645664 : Int) * (7448544694580745728911542040133465488545203722293198986214502204518856206556355980302119705693809611 : Int) = (1036242010571078602819938862911900887624162911111474649760702060019443746161776168152651278911520 : Int) * 5101168693778615516352849 * 7300821774101481479690317330155361293376484469502966703120137958341759882695 := rfl
  have hBridge23 : ((q11EdgeS001G009082F00LogY ^ 2) * q11EdgeS001G009082F00LogH2) = N3.frac (1036242010571078602819938862911900887624162911111474649760702060019443746161776168152651278911520) (7448544694580745728911542040133465488545203722293198986214502204518856206556355980302119705693809611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7448544694580745728911542040133465488545203722293198986214502204518856206556355980302119705693809611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7448544694580745728911542040133465488545203722293198986214502204518856206556355980302119705693809611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7448544694580745728911542040133465488545203722293198986214502204518856206556355980302119705693809611 + (1036242010571078602819938862911900887624162911111474649760702060019443746161776168152651278911520 : Int) * 3) * (7448544694580745728911542040133465488545203722293198986214502204518856206556355980302119705693809611 : Int) = (2483884473537486321573333952240733730402692070342177803387928103566304845931613769602192553176848057 : Int) * 3 * 7448544694580745728911542040133465488545203722293198986214502204518856206556355980302119705693809611 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G009082F00LogY ^ 2) * q11EdgeS001G009082F00LogH2)) = N3.frac (2483884473537486321573333952240733730402692070342177803387928103566304845931613769602192553176848057) (7448544694580745728911542040133465488545203722293198986214502204518856206556355980302119705693809611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7448544694580745728911542040133465488545203722293198986214502204518856206556355980302119705693809611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7448544694580745728911542040133465488545203722293198986214502204518856206556355980302119705693809611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2483884473537486321573333952240733730402692070342177803387928103566304845931613769602192553176848057 : Int) * 7448544694580745728911542040133465488545203722293198986214502204518856206556355980302119705693809611 = (2483884473537486321573333952240733730402692070342177803387928103566304845931613769602192553176848057 : Int) * 7448544694580745728911542040133465488545203722293198986214502204518856206556355980302119705693809611 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G009082F00LogY ^ 2) * q11EdgeS001G009082F00LogH2)) = q11EdgeS001G009082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082F00LogY ^ 2) 1 4 q11EdgeS001G009082F00LogH2 q11EdgeS001G009082F00LogH1 q11EdgeS001G009082F00LogH2_exact hBridge32
theorem q11EdgeS001G009082F00LogH0_exact : hsum (q11EdgeS001G009082F00LogY ^ 2) 0 6 = q11EdgeS001G009082F00LogH0 := by
  have hBridge1 : q11EdgeS001G009082F00LogY = N3.frac (59553440905) (2258576696457) := rfl
  have hInt2 : (2258576696457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258576696457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5101168693778615516352849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59553440905 : Int) * (59553440905 : Int) * (5101168693778615516352849 : Int) = (3546612323625327219025 : Int) * 2258576696457 * 2258576696457 := rfl
  have hBridge6 : (q11EdgeS001G009082F00LogY * q11EdgeS001G009082F00LogY) = N3.frac (3546612323625327219025) (5101168693778615516352849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F00LogY ^ 2) = (q11EdgeS001G009082F00LogY * q11EdgeS001G009082F00LogY) := pow_two q11EdgeS001G009082F00LogY
  have hBridge8 : (q11EdgeS001G009082F00LogY ^ 2) = N3.frac (3546612323625327219025) (5101168693778615516352849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082F00LogH0 = N3.frac (38005092385490409003326037007270331374891423238660010065172756839108087832113827549645000728574251431638960216544378088116164) (37996283010206099346365284507801561665397662981020001885022883648420586898795412112240451312533459853371884767308879303431739) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082F00LogH1 = N3.frac (2483884473537486321573333952240733730402692070342177803387928103566304845931613769602192553176848057) (7448544694580745728911542040133465488545203722293198986214502204518856206556355980302119705693809611) := rfl
  have hInt19 : (5101168693778615516352849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7448544694580745728911542040133465488545203722293198986214502204518856206556355980302119705693809611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37996283010206099346365284507801561665397662981020001885022883648420586898795412112240451312533459853371884767308879303431739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3546612323625327219025 : Int) * (2483884473537486321573333952240733730402692070342177803387928103566304845931613769602192553176848057 : Int) * (37996283010206099346365284507801561665397662981020001885022883648420586898795412112240451312533459853371884767308879303431739 : Int) = (8809375284309656960752499468769709493760257640008180149873190687500933318415437404549416040791578267075449235498784684425 : Int) * 5101168693778615516352849 * 7448544694580745728911542040133465488545203722293198986214502204518856206556355980302119705693809611 := rfl
  have hBridge23 : ((q11EdgeS001G009082F00LogY ^ 2) * q11EdgeS001G009082F00LogH1) = N3.frac (8809375284309656960752499468769709493760257640008180149873190687500933318415437404549416040791578267075449235498784684425) (37996283010206099346365284507801561665397662981020001885022883648420586898795412112240451312533459853371884767308879303431739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37996283010206099346365284507801561665397662981020001885022883648420586898795412112240451312533459853371884767308879303431739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37996283010206099346365284507801561665397662981020001885022883648420586898795412112240451312533459853371884767308879303431739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37996283010206099346365284507801561665397662981020001885022883648420586898795412112240451312533459853371884767308879303431739 + (8809375284309656960752499468769709493760257640008180149873190687500933318415437404549416040791578267075449235498784684425 : Int) * 1) * (37996283010206099346365284507801561665397662981020001885022883648420586898795412112240451312533459853371884767308879303431739 : Int) = (38005092385490409003326037007270331374891423238660010065172756839108087832113827549645000728574251431638960216544378088116164 : Int) * 1 * 37996283010206099346365284507801561665397662981020001885022883648420586898795412112240451312533459853371884767308879303431739 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G009082F00LogY ^ 2) * q11EdgeS001G009082F00LogH1)) = N3.frac (38005092385490409003326037007270331374891423238660010065172756839108087832113827549645000728574251431638960216544378088116164) (37996283010206099346365284507801561665397662981020001885022883648420586898795412112240451312533459853371884767308879303431739) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37996283010206099346365284507801561665397662981020001885022883648420586898795412112240451312533459853371884767308879303431739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37996283010206099346365284507801561665397662981020001885022883648420586898795412112240451312533459853371884767308879303431739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38005092385490409003326037007270331374891423238660010065172756839108087832113827549645000728574251431638960216544378088116164 : Int) * 37996283010206099346365284507801561665397662981020001885022883648420586898795412112240451312533459853371884767308879303431739 = (38005092385490409003326037007270331374891423238660010065172756839108087832113827549645000728574251431638960216544378088116164 : Int) * 37996283010206099346365284507801561665397662981020001885022883648420586898795412112240451312533459853371884767308879303431739 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G009082F00LogY ^ 2) * q11EdgeS001G009082F00LogH1)) = q11EdgeS001G009082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082F00LogY ^ 2) 0 5 q11EdgeS001G009082F00LogH1 q11EdgeS001G009082F00LogH0 q11EdgeS001G009082F00LogH1_exact hBridge32
theorem q11EdgeS001G009082F00LogP0_exact : (q11EdgeS001G009082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G009082F00LogP0 := by
  have hBridge1 : q11EdgeS001G009082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G009082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G009082F00LogP1_exact : (q11EdgeS001G009082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G009082F00LogP1 := by
  have hBridge1 : q11EdgeS001G009082F00LogP1 = N3.frac (3546612323625327219025) (5101168693778615516352849) := rfl
  have hBridge2 : q11EdgeS001G009082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G009082F00LogY = N3.frac (59553440905) (2258576696457) := rfl
  have hInt4 : (2258576696457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2258576696457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5101168693778615516352849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (59553440905 : Int) * (59553440905 : Int) * (5101168693778615516352849 : Int) = (3546612323625327219025 : Int) * 2258576696457 * 2258576696457 := rfl
  have hBridge8 : (q11EdgeS001G009082F00LogY * q11EdgeS001G009082F00LogY) = N3.frac (3546612323625327219025) (5101168693778615516352849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082F00LogY ^ 2) = (q11EdgeS001G009082F00LogY * q11EdgeS001G009082F00LogY) := pow_two q11EdgeS001G009082F00LogY
  have hBridge10 : (q11EdgeS001G009082F00LogY ^ 2) = N3.frac (3546612323625327219025) (5101168693778615516352849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5101168693778615516352849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5101168693778615516352849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3546612323625327219025 : Int) * (5101168693778615516352849 : Int) = (3546612323625327219025 : Int) * 1 * 5101168693778615516352849 := rfl
  have hBridge15 : (q11EdgeS001G009082F00LogP0 * (q11EdgeS001G009082F00LogY ^ 2)) = N3.frac (3546612323625327219025) (5101168693778615516352849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5101168693778615516352849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5101168693778615516352849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3546612323625327219025 : Int) * 5101168693778615516352849 = (3546612323625327219025 : Int) * 5101168693778615516352849 := rfl
  have hBridge19 : (q11EdgeS001G009082F00LogP0 * (q11EdgeS001G009082F00LogY ^ 2)) = q11EdgeS001G009082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082F00LogY ^ 2) 0 q11EdgeS001G009082F00LogP0 q11EdgeS001G009082F00LogP1 q11EdgeS001G009082F00LogP0_exact hBridge19
theorem q11EdgeS001G009082F00LogP2_exact : (q11EdgeS001G009082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G009082F00LogP2 := by
  have hBridge1 : q11EdgeS001G009082F00LogP2 = N3.frac (12578458974091042771193804221003540321950625) (26021922042387026441412607842618127668534670416801) := rfl
  have hBridge2 : q11EdgeS001G009082F00LogP1 = N3.frac (3546612323625327219025) (5101168693778615516352849) := rfl
  have hBridge3 : q11EdgeS001G009082F00LogY = N3.frac (59553440905) (2258576696457) := rfl
  have hInt4 : (2258576696457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2258576696457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5101168693778615516352849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (59553440905 : Int) * (59553440905 : Int) * (5101168693778615516352849 : Int) = (3546612323625327219025 : Int) * 2258576696457 * 2258576696457 := rfl
  have hBridge8 : (q11EdgeS001G009082F00LogY * q11EdgeS001G009082F00LogY) = N3.frac (3546612323625327219025) (5101168693778615516352849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082F00LogY ^ 2) = (q11EdgeS001G009082F00LogY * q11EdgeS001G009082F00LogY) := pow_two q11EdgeS001G009082F00LogY
  have hBridge10 : (q11EdgeS001G009082F00LogY ^ 2) = N3.frac (3546612323625327219025) (5101168693778615516352849) := hBridge9.trans hBridge8
  have hInt11 : (5101168693778615516352849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5101168693778615516352849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26021922042387026441412607842618127668534670416801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3546612323625327219025 : Int) * (3546612323625327219025 : Int) * (26021922042387026441412607842618127668534670416801 : Int) = (12578458974091042771193804221003540321950625 : Int) * 5101168693778615516352849 * 5101168693778615516352849 := rfl
  have hBridge15 : (q11EdgeS001G009082F00LogP1 * (q11EdgeS001G009082F00LogY ^ 2)) = N3.frac (12578458974091042771193804221003540321950625) (26021922042387026441412607842618127668534670416801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26021922042387026441412607842618127668534670416801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26021922042387026441412607842618127668534670416801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12578458974091042771193804221003540321950625 : Int) * 26021922042387026441412607842618127668534670416801 = (12578458974091042771193804221003540321950625 : Int) * 26021922042387026441412607842618127668534670416801 := rfl
  have hBridge19 : (q11EdgeS001G009082F00LogP1 * (q11EdgeS001G009082F00LogY ^ 2)) = q11EdgeS001G009082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082F00LogY ^ 2) 1 q11EdgeS001G009082F00LogP1 q11EdgeS001G009082F00LogP2 q11EdgeS001G009082F00LogP1_exact hBridge19
theorem q11EdgeS001G009082F00LogP3_exact : (q11EdgeS001G009082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G009082F00LogP3 := by
  have hBridge1 : q11EdgeS001G009082F00LogP3 = N3.frac (44610917609726882786124421774733522505287924386756712494610640625) (132742214074572390539823951457370205334117899445508485511275235606213816049) := rfl
  have hBridge2 : q11EdgeS001G009082F00LogP2 = N3.frac (12578458974091042771193804221003540321950625) (26021922042387026441412607842618127668534670416801) := rfl
  have hBridge3 : q11EdgeS001G009082F00LogY = N3.frac (59553440905) (2258576696457) := rfl
  have hInt4 : (2258576696457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2258576696457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5101168693778615516352849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (59553440905 : Int) * (59553440905 : Int) * (5101168693778615516352849 : Int) = (3546612323625327219025 : Int) * 2258576696457 * 2258576696457 := rfl
  have hBridge8 : (q11EdgeS001G009082F00LogY * q11EdgeS001G009082F00LogY) = N3.frac (3546612323625327219025) (5101168693778615516352849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082F00LogY ^ 2) = (q11EdgeS001G009082F00LogY * q11EdgeS001G009082F00LogY) := pow_two q11EdgeS001G009082F00LogY
  have hBridge10 : (q11EdgeS001G009082F00LogY ^ 2) = N3.frac (3546612323625327219025) (5101168693778615516352849) := hBridge9.trans hBridge8
  have hInt11 : (26021922042387026441412607842618127668534670416801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5101168693778615516352849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (132742214074572390539823951457370205334117899445508485511275235606213816049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12578458974091042771193804221003540321950625 : Int) * (3546612323625327219025 : Int) * (132742214074572390539823951457370205334117899445508485511275235606213816049 : Int) = (44610917609726882786124421774733522505287924386756712494610640625 : Int) * 26021922042387026441412607842618127668534670416801 * 5101168693778615516352849 := rfl
  have hBridge15 : (q11EdgeS001G009082F00LogP2 * (q11EdgeS001G009082F00LogY ^ 2)) = N3.frac (44610917609726882786124421774733522505287924386756712494610640625) (132742214074572390539823951457370205334117899445508485511275235606213816049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (132742214074572390539823951457370205334117899445508485511275235606213816049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (132742214074572390539823951457370205334117899445508485511275235606213816049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44610917609726882786124421774733522505287924386756712494610640625 : Int) * 132742214074572390539823951457370205334117899445508485511275235606213816049 = (44610917609726882786124421774733522505287924386756712494610640625 : Int) * 132742214074572390539823951457370205334117899445508485511275235606213816049 := rfl
  have hBridge19 : (q11EdgeS001G009082F00LogP2 * (q11EdgeS001G009082F00LogY ^ 2)) = q11EdgeS001G009082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082F00LogY ^ 2) 2 q11EdgeS001G009082F00LogP2 q11EdgeS001G009082F00LogP3 q11EdgeS001G009082F00LogP2_exact hBridge19
theorem q11EdgeS001G009082F00LogP4_exact : (q11EdgeS001G009082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G009082F00LogP4 := by
  have hBridge1 : q11EdgeS001G009082F00LogP4 = N3.frac (158217630162891488200689359579948769484482253931837523150039222691055764077204937890625) (677140426780067793537412912739405953504109429299381726019500200410805109686941452754738155063073601) := rfl
  have hBridge2 : q11EdgeS001G009082F00LogP3 = N3.frac (44610917609726882786124421774733522505287924386756712494610640625) (132742214074572390539823951457370205334117899445508485511275235606213816049) := rfl
  have hBridge3 : q11EdgeS001G009082F00LogY = N3.frac (59553440905) (2258576696457) := rfl
  have hInt4 : (2258576696457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2258576696457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5101168693778615516352849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (59553440905 : Int) * (59553440905 : Int) * (5101168693778615516352849 : Int) = (3546612323625327219025 : Int) * 2258576696457 * 2258576696457 := rfl
  have hBridge8 : (q11EdgeS001G009082F00LogY * q11EdgeS001G009082F00LogY) = N3.frac (3546612323625327219025) (5101168693778615516352849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082F00LogY ^ 2) = (q11EdgeS001G009082F00LogY * q11EdgeS001G009082F00LogY) := pow_two q11EdgeS001G009082F00LogY
  have hBridge10 : (q11EdgeS001G009082F00LogY ^ 2) = N3.frac (3546612323625327219025) (5101168693778615516352849) := hBridge9.trans hBridge8
  have hInt11 : (132742214074572390539823951457370205334117899445508485511275235606213816049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5101168693778615516352849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (677140426780067793537412912739405953504109429299381726019500200410805109686941452754738155063073601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44610917609726882786124421774733522505287924386756712494610640625 : Int) * (3546612323625327219025 : Int) * (677140426780067793537412912739405953504109429299381726019500200410805109686941452754738155063073601 : Int) = (158217630162891488200689359579948769484482253931837523150039222691055764077204937890625 : Int) * 132742214074572390539823951457370205334117899445508485511275235606213816049 * 5101168693778615516352849 := rfl
  have hBridge15 : (q11EdgeS001G009082F00LogP3 * (q11EdgeS001G009082F00LogY ^ 2)) = N3.frac (158217630162891488200689359579948769484482253931837523150039222691055764077204937890625) (677140426780067793537412912739405953504109429299381726019500200410805109686941452754738155063073601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (677140426780067793537412912739405953504109429299381726019500200410805109686941452754738155063073601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (677140426780067793537412912739405953504109429299381726019500200410805109686941452754738155063073601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (158217630162891488200689359579948769484482253931837523150039222691055764077204937890625 : Int) * 677140426780067793537412912739405953504109429299381726019500200410805109686941452754738155063073601 = (158217630162891488200689359579948769484482253931837523150039222691055764077204937890625 : Int) * 677140426780067793537412912739405953504109429299381726019500200410805109686941452754738155063073601 := rfl
  have hBridge19 : (q11EdgeS001G009082F00LogP3 * (q11EdgeS001G009082F00LogY ^ 2)) = q11EdgeS001G009082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082F00LogY ^ 2) 3 q11EdgeS001G009082F00LogP3 q11EdgeS001G009082F00LogP4 q11EdgeS001G009082F00LogP3_exact hBridge19
theorem q11EdgeS001G009082F00LogP5_exact : (q11EdgeS001G009082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G009082F00LogP5 := by
  have hBridge1 : q11EdgeS001G009082F00LogP5 = N3.frac (561136596950505240034860871850605087876388725243172232380886715388997679701466333810935310378017380869140625) (3454207546382372667851389500709232878672514816456363807729353058947326081708673828385495573866678168488353160664443573039249) := rfl
  have hBridge2 : q11EdgeS001G009082F00LogP4 = N3.frac (158217630162891488200689359579948769484482253931837523150039222691055764077204937890625) (677140426780067793537412912739405953504109429299381726019500200410805109686941452754738155063073601) := rfl
  have hBridge3 : q11EdgeS001G009082F00LogY = N3.frac (59553440905) (2258576696457) := rfl
  have hInt4 : (2258576696457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2258576696457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5101168693778615516352849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (59553440905 : Int) * (59553440905 : Int) * (5101168693778615516352849 : Int) = (3546612323625327219025 : Int) * 2258576696457 * 2258576696457 := rfl
  have hBridge8 : (q11EdgeS001G009082F00LogY * q11EdgeS001G009082F00LogY) = N3.frac (3546612323625327219025) (5101168693778615516352849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082F00LogY ^ 2) = (q11EdgeS001G009082F00LogY * q11EdgeS001G009082F00LogY) := pow_two q11EdgeS001G009082F00LogY
  have hBridge10 : (q11EdgeS001G009082F00LogY ^ 2) = N3.frac (3546612323625327219025) (5101168693778615516352849) := hBridge9.trans hBridge8
  have hInt11 : (677140426780067793537412912739405953504109429299381726019500200410805109686941452754738155063073601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5101168693778615516352849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3454207546382372667851389500709232878672514816456363807729353058947326081708673828385495573866678168488353160664443573039249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (158217630162891488200689359579948769484482253931837523150039222691055764077204937890625 : Int) * (3546612323625327219025 : Int) * (3454207546382372667851389500709232878672514816456363807729353058947326081708673828385495573866678168488353160664443573039249 : Int) = (561136596950505240034860871850605087876388725243172232380886715388997679701466333810935310378017380869140625 : Int) * 677140426780067793537412912739405953504109429299381726019500200410805109686941452754738155063073601 * 5101168693778615516352849 := rfl
  have hBridge15 : (q11EdgeS001G009082F00LogP4 * (q11EdgeS001G009082F00LogY ^ 2)) = N3.frac (561136596950505240034860871850605087876388725243172232380886715388997679701466333810935310378017380869140625) (3454207546382372667851389500709232878672514816456363807729353058947326081708673828385495573866678168488353160664443573039249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3454207546382372667851389500709232878672514816456363807729353058947326081708673828385495573866678168488353160664443573039249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3454207546382372667851389500709232878672514816456363807729353058947326081708673828385495573866678168488353160664443573039249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (561136596950505240034860871850605087876388725243172232380886715388997679701466333810935310378017380869140625 : Int) * 3454207546382372667851389500709232878672514816456363807729353058947326081708673828385495573866678168488353160664443573039249 = (561136596950505240034860871850605087876388725243172232380886715388997679701466333810935310378017380869140625 : Int) * 3454207546382372667851389500709232878672514816456363807729353058947326081708673828385495573866678168488353160664443573039249 := rfl
  have hBridge19 : (q11EdgeS001G009082F00LogP4 * (q11EdgeS001G009082F00LogY ^ 2)) = q11EdgeS001G009082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082F00LogY ^ 2) 4 q11EdgeS001G009082F00LogP4 q11EdgeS001G009082F00LogP5 q11EdgeS001G009082F00LogP4_exact hBridge19
theorem q11EdgeS001G009082F00LogP6_exact : (q11EdgeS001G009082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G009082F00LogP6 := by
  have hBridge1 : q11EdgeS001G009082F00LogP6 = N3.frac (1990133969981840093047922255015569462716023938550953715489650163409453853745396050793390358679160739071539421316935819472900390625) (17620495397419604452618814404183720117620896639013361887446782419556609877606592091334907051867659563833279743415836194306799418893683798690809970401) := rfl
  have hBridge2 : q11EdgeS001G009082F00LogP5 = N3.frac (561136596950505240034860871850605087876388725243172232380886715388997679701466333810935310378017380869140625) (3454207546382372667851389500709232878672514816456363807729353058947326081708673828385495573866678168488353160664443573039249) := rfl
  have hBridge3 : q11EdgeS001G009082F00LogY = N3.frac (59553440905) (2258576696457) := rfl
  have hInt4 : (2258576696457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2258576696457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5101168693778615516352849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (59553440905 : Int) * (59553440905 : Int) * (5101168693778615516352849 : Int) = (3546612323625327219025 : Int) * 2258576696457 * 2258576696457 := rfl
  have hBridge8 : (q11EdgeS001G009082F00LogY * q11EdgeS001G009082F00LogY) = N3.frac (3546612323625327219025) (5101168693778615516352849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082F00LogY ^ 2) = (q11EdgeS001G009082F00LogY * q11EdgeS001G009082F00LogY) := pow_two q11EdgeS001G009082F00LogY
  have hBridge10 : (q11EdgeS001G009082F00LogY ^ 2) = N3.frac (3546612323625327219025) (5101168693778615516352849) := hBridge9.trans hBridge8
  have hInt11 : (3454207546382372667851389500709232878672514816456363807729353058947326081708673828385495573866678168488353160664443573039249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5101168693778615516352849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17620495397419604452618814404183720117620896639013361887446782419556609877606592091334907051867659563833279743415836194306799418893683798690809970401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (561136596950505240034860871850605087876388725243172232380886715388997679701466333810935310378017380869140625 : Int) * (3546612323625327219025 : Int) * (17620495397419604452618814404183720117620896639013361887446782419556609877606592091334907051867659563833279743415836194306799418893683798690809970401 : Int) = (1990133969981840093047922255015569462716023938550953715489650163409453853745396050793390358679160739071539421316935819472900390625 : Int) * 3454207546382372667851389500709232878672514816456363807729353058947326081708673828385495573866678168488353160664443573039249 * 5101168693778615516352849 := rfl
  have hBridge15 : (q11EdgeS001G009082F00LogP5 * (q11EdgeS001G009082F00LogY ^ 2)) = N3.frac (1990133969981840093047922255015569462716023938550953715489650163409453853745396050793390358679160739071539421316935819472900390625) (17620495397419604452618814404183720117620896639013361887446782419556609877606592091334907051867659563833279743415836194306799418893683798690809970401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17620495397419604452618814404183720117620896639013361887446782419556609877606592091334907051867659563833279743415836194306799418893683798690809970401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17620495397419604452618814404183720117620896639013361887446782419556609877606592091334907051867659563833279743415836194306799418893683798690809970401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1990133969981840093047922255015569462716023938550953715489650163409453853745396050793390358679160739071539421316935819472900390625 : Int) * 17620495397419604452618814404183720117620896639013361887446782419556609877606592091334907051867659563833279743415836194306799418893683798690809970401 = (1990133969981840093047922255015569462716023938550953715489650163409453853745396050793390358679160739071539421316935819472900390625 : Int) * 17620495397419604452618814404183720117620896639013361887446782419556609877606592091334907051867659563833279743415836194306799418893683798690809970401 := rfl
  have hBridge19 : (q11EdgeS001G009082F00LogP5 * (q11EdgeS001G009082F00LogY ^ 2)) = q11EdgeS001G009082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082F00LogY ^ 2) 5 q11EdgeS001G009082F00LogP5 q11EdgeS001G009082F00LogP6 q11EdgeS001G009082F00LogP5_exact hBridge19
def q11EdgeS001G009082F00LogPositive : QI := ⟨((293045844017 : Rat) / 137438953472), ((1172183376069 : Rat) / 549755813888)⟩
theorem q11EdgeS001G009082F00LogPositive_exact : logPos q11EdgeS001G009082F00LogArgument q11EdgeS001G009082F00LogK = q11EdgeS001G009082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G009082F00LogArgument q11EdgeS001G009082F00LogK q11EdgeS001G009082F00LogDown q11EdgeS001G009082F00LogUp q11EdgeS001G009082F00LogY q11EdgeS001G009082F00LogH0 q11EdgeS001G009082F00LogP6 q11EdgeS001G009082F00LogPositive
    q11EdgeS001G009082F00LogDown_exact q11EdgeS001G009082F00LogUp_exact q11EdgeS001G009082F00LogY_exact q11EdgeS001G009082F00LogH0_exact q11EdgeS001G009082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082F00LogDown = N3.frac (1159065068681) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G009082F00LogUp = N3.frac (579532534341) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G009082F00LogY = N3.frac (59553440905) (2258576696457) := rfl
  have hBridge7 : q11EdgeS001G009082F00LogH0 = N3.frac (38005092385490409003326037007270331374891423238660010065172756839108087832113827549645000728574251431638960216544378088116164) (37996283010206099346365284507801561665397662981020001885022883648420586898795412112240451312533459853371884767308879303431739) := rfl
  have hBridge8 : q11EdgeS001G009082F00LogP6 = N3.frac (1990133969981840093047922255015569462716023938550953715489650163409453853745396050793390358679160739071539421316935819472900390625) (17620495397419604452618814404183720117620896639013361887446782419556609877606592091334907051867659563833279743415836194306799418893683798690809970401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1159065068681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1159065068680 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G009082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2258576696457 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2258576696456 rfl
  have hInt15 : (0 : Int) * 2258576696457 ≤ (59553440905 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59553440905 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G009082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2258576696457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37996283010206099346365284507801561665397662981020001885022883648420586898795412112240451312533459853371884767308879303431739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (85817519358836527476425651294019372389939424862880398549714897296497652603590436481171923018304571394905107110032168767267796373822648723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (59553440905 : Int) * (38005092385490409003326037007270331374891423238660010065172756839108087832113827549645000728574251431638960216544378088116164 : Int) * (85817519358836527476425651294019372389939424862880398549714897296497652603590436481171923018304571394905107110032168767267796373822648723 : Int) = (2263334023468368552023857093360316734894363774634882620802970973033758101617340390211144504617828627538722464551621623780602855549288420 : Int) * 2258576696457 * 37996283010206099346365284507801561665397662981020001885022883648420586898795412112240451312533459853371884767308879303431739 := rfl
  have hBridge21 : (q11EdgeS001G009082F00LogY * q11EdgeS001G009082F00LogH0) = N3.frac (2263334023468368552023857093360316734894363774634882620802970973033758101617340390211144504617828627538722464551621623780602855549288420) (85817519358836527476425651294019372389939424862880398549714897296497652603590436481171923018304571394905107110032168767267796373822648723) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (85817519358836527476425651294019372389939424862880398549714897296497652603590436481171923018304571394905107110032168767267796373822648723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (85817519358836527476425651294019372389939424862880398549714897296497652603590436481171923018304571394905107110032168767267796373822648723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (2263334023468368552023857093360316734894363774634882620802970973033758101617340390211144504617828627538722464551621623780602855549288420 : Int) * (85817519358836527476425651294019372389939424862880398549714897296497652603590436481171923018304571394905107110032168767267796373822648723 : Int) = (4526668046936737104047714186720633469788727549269765241605941946067516203234680780422289009235657255077444929103243247561205711098576840 : Int) * 1 * 85817519358836527476425651294019372389939424862880398549714897296497652603590436481171923018304571394905107110032168767267796373822648723 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G009082F00LogY * q11EdgeS001G009082F00LogH0)) = N3.frac (4526668046936737104047714186720633469788727549269765241605941946067516203234680780422289009235657255077444929103243247561205711098576840) (85817519358836527476425651294019372389939424862880398549714897296497652603590436481171923018304571394905107110032168767267796373822648723) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2258576696457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17620495397419604452618814404183720117620896639013361887446782419556609877606592091334907051867659563833279743415836194306799418893683798690809970401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (39797240284639743546843449619285273342956896205253053355630984095556233288063031867533137184414411689638890478399675908555702182657823663750232204513848531569257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59553440905 : Int) * (1990133969981840093047922255015569462716023938550953715489650163409453853745396050793390358679160739071539421316935819472900390625 : Int) * (39797240284639743546843449619285273342956896205253053355630984095556233288063031867533137184414411689638890478399675908555702182657823663750232204513848531569257 : Int) = (118519325774346557904489139347104055852781332421059573426803064145728503397350956626744551090196152929293047494776034600657121662037353515625 : Int) * 2258576696457 * 17620495397419604452618814404183720117620896639013361887446782419556609877606592091334907051867659563833279743415836194306799418893683798690809970401 := rfl
  have hBridge31 : (q11EdgeS001G009082F00LogY * q11EdgeS001G009082F00LogP6) = N3.frac (118519325774346557904489139347104055852781332421059573426803064145728503397350956626744551090196152929293047494776034600657121662037353515625) (39797240284639743546843449619285273342956896205253053355630984095556233288063031867533137184414411689638890478399675908555702182657823663750232204513848531569257) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2258576696457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2258576696457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5101168693778615516352849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (59553440905 : Int) * (59553440905 : Int) * (5101168693778615516352849 : Int) = (3546612323625327219025 : Int) * 2258576696457 * 2258576696457 := rfl
  have hBridge36 : (q11EdgeS001G009082F00LogY * q11EdgeS001G009082F00LogY) = N3.frac (3546612323625327219025) (5101168693778615516352849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G009082F00LogY ^ 2) = (q11EdgeS001G009082F00LogY * q11EdgeS001G009082F00LogY) := pow_two q11EdgeS001G009082F00LogY
  have hBridge38 : (q11EdgeS001G009082F00LogY ^ 2) = N3.frac (3546612323625327219025) (5101168693778615516352849) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5101168693778615516352849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5101168693778615516352849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5101168693778615516352849 - (3546612323625327219025 : Int) * 1) * (5101168693778615516352849 : Int) = (5097622081454990189133824 : Int) * 1 * 5101168693778615516352849 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G009082F00LogY ^ 2)) = N3.frac (5097622081454990189133824) (5101168693778615516352849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (39797240284639743546843449619285273342956896205253053355630984095556233288063031867533137184414411689638890478399675908555702182657823663750232204513848531569257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5101168693778615516352849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (39769571059936015845205749196225355956039646327780935092430140175150350122663259208983672015502304099377949429845776310159402741163825558829198158171710980882432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5097622081454990189133824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (118519325774346557904489139347104055852781332421059573426803064145728503397350956626744551090196152929293047494776034600657121662037353515625 : Int) * 5101168693778615516352849 * (39769571059936015845205749196225355956039646327780935092430140175150350122663259208983672015502304099377949429845776310159402741163825558829198158171710980882432 : Int) = (118519325774346557904489139347104055852781332421059573426803064145728503397350956626744551090196152929293047494776034600657121662037353515625 : Int) * 39797240284639743546843449619285273342956896205253053355630984095556233288063031867533137184414411689638890478399675908555702182657823663750232204513848531569257 * (5097622081454990189133824 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G009082F00LogY * q11EdgeS001G009082F00LogP6) / ((1 : Rat) - (q11EdgeS001G009082F00LogY ^ 2))) = N3.frac (118519325774346557904489139347104055852781332421059573426803064145728503397350956626744551090196152929293047494776034600657121662037353515625) (39769571059936015845205749196225355956039646327780935092430140175150350122663259208983672015502304099377949429845776310159402741163825558829198158171710980882432) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (39769571059936015845205749196225355956039646327780935092430140175150350122663259208983672015502304099377949429845776310159402741163825558829198158171710980882432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19884785529968007922602874598112677978019823163890467546215070087575175061331629604491836007751152049688974714922888155079701370581912779414599079085855490441216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (118519325774346557904489139347104055852781332421059573426803064145728503397350956626744551090196152929293047494776034600657121662037353515625 : Int) * (19884785529968007922602874598112677978019823163890467546215070087575175061331629604491836007751152049688974714922888155079701370581912779414599079085855490441216 : Int) = (118519325774346557904489139347104055852781332421059573426803064145728503397350956626744551090196152929293047494776034600657121662037353515625 : Int) * 1 * 39769571059936015845205749196225355956039646327780935092430140175150350122663259208983672015502304099377949429845776310159402741163825558829198158171710980882432 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G009082F00LogY * q11EdgeS001G009082F00LogP6) / ((1 : Rat) - (q11EdgeS001G009082F00LogY ^ 2)))) = N3.frac (118519325774346557904489139347104055852781332421059573426803064145728503397350956626744551090196152929293047494776034600657121662037353515625) (19884785529968007922602874598112677978019823163890467546215070087575175061331629604491836007751152049688974714922888155079701370581912779414599079085855490441216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS001G009082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G009082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G009082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G009082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((579532534341 : Int) * 1099511627776 - (1159065068681 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G009082F00LogUp - q11EdgeS001G009082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1159065068681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1159065068681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1159065068681 : Int) = (1 : Int) * 1099511627776 * (1159065068681 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G009082F00LogUp - q11EdgeS001G009082F00LogDown) / q11EdgeS001G009082F00LogDown) = N3.frac (1) (1159065068681) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (85817519358836527476425651294019372389939424862880398549714897296497652603590436481171923018304571394905107110032168767267796373822648723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (19884785529968007922602874598112677978019823163890467546215070087575175061331629604491836007751152049688974714922888155079701370581912779414599079085855490441216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (72910880276549362382877206859746485919406018267598381002788590321108975224882641883136732028420890848859573954717256568625571692133680191186863289981470131617792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((4526668046936737104047714186720633469788727549269765241605941946067516203234680780422289009235657255077444929103243247561205711098576840 : Int) * 19884785529968007922602874598112677978019823163890467546215070087575175061331629604491836007751152049688974714922888155079701370581912779414599079085855490441216 - (118519325774346557904489139347104055852781332421059573426803064145728503397350956626744551090196152929293047494776034600657121662037353515625 : Int) * 85817519358836527476425651294019372389939424862880398549714897296497652603590436481171923018304571394905107110032168767267796373822648723) * (72910880276549362382877206859746485919406018267598381002788590321108975224882641883136732028420890848859573954717256568625571692133680191186863289981470131617792 : Int) = (3845873831913574169983330143249279654841664418392813747284720704438661058716947589853632498553710167854373226012119569578494137151249750994499838429976154948735 : Int) * 85817519358836527476425651294019372389939424862880398549714897296497652603590436481171923018304571394905107110032168767267796373822648723 * 19884785529968007922602874598112677978019823163890467546215070087575175061331629604491836007751152049688974714922888155079701370581912779414599079085855490441216 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G009082F00LogY * q11EdgeS001G009082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G009082F00LogY * q11EdgeS001G009082F00LogP6) / ((1 : Rat) - (q11EdgeS001G009082F00LogY ^ 2))))) = N3.frac (3845873831913574169983330143249279654841664418392813747284720704438661058716947589853632498553710167854373226012119569578494137151249750994499838429976154948735) (72910880276549362382877206859746485919406018267598381002788590321108975224882641883136732028420890848859573954717256568625571692133680191186863289981470131617792) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G009082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (72910880276549362382877206859746485919406018267598381002788590321108975224882641883136732028420890848859573954717256568625571692133680191186863289981470131617792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (34766616953158074561537364416001551589682587751197042943376822624735343563500710431640974058351941513471400239332798275292192312304344268411094326964125696000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((3845873831913574169983330143249279654841664418392813747284720704438661058716947589853632498553710167854373226012119569578494137151249750994499838429976154948735 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 72910880276549362382877206859746485919406018267598381002788590321108975224882641883136732028420890848859573954717256568625571692133680191186863289981470131617792) * (34766616953158074561537364416001551589682587751197042943376822624735343563500710431640974058351941513471400239332798275292192312304344268411094326964125696000000000000000000000 : Int) = (74129003104884778222277834201928038786922461448190895610970096838225716996069242621998821629808795029304448235973184391110999273408594074408786165552933989060925366885893234571 : Int) * 72910880276549362382877206859746485919406018267598381002788590321108975224882641883136732028420890848859573954717256568625571692133680191186863289981470131617792 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G009082F00LogY * q11EdgeS001G009082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G009082F00LogY * q11EdgeS001G009082F00LogP6) / ((1 : Rat) - (q11EdgeS001G009082F00LogY ^ 2))))) + ((q11EdgeS001G009082F00LogK : Rat) * L2.lo)) = N3.frac (74129003104884778222277834201928038786922461448190895610970096838225716996069242621998821629808795029304448235973184391110999273408594074408786165552933989060925366885893234571) (34766616953158074561537364416001551589682587751197042943376822624735343563500710431640974058351941513471400239332798275292192312304344268411094326964125696000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (85817519358836527476425651294019372389939424862880398549714897296497652603590436481171923018304571394905107110032168767267796373822648723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (19884785529968007922602874598112677978019823163890467546215070087575175061331629604491836007751152049688974714922888155079701370581912779414599079085855490441216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (218732640829648087148631620579239457758218054802795143008365770963326925674647925649410196085262672546578721864151769705876715076401040573560589869944410394853376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((4526668046936737104047714186720633469788727549269765241605941946067516203234680780422289009235657255077444929103243247561205711098576840 : Int) * 19884785529968007922602874598112677978019823163890467546215070087575175061331629604491836007751152049688974714922888155079701370581912779414599079085855490441216 + (118519325774346557904489139347104055852781332421059573426803064145728503397350956626744551090196152929293047494776034600657121662037353515625 : Int) * 85817519358836527476425651294019372389939424862880398549714897296497652603590436481171923018304571394905107110032168767267796373822648723) * (218732640829648087148631620579239457758218054802795143008365770963326925674647925649410196085262672546578721864151769705876715076401040573560589869944410394853376 : Int) = (11537621495740722512557415596783463238423754320814730470615351426579293791540510180766924570402851549351499802020674073179929456338822014197956191854750242189955 : Int) * 85817519358836527476425651294019372389939424862880398549714897296497652603590436481171923018304571394905107110032168767267796373822648723 * 19884785529968007922602874598112677978019823163890467546215070087575175061331629604491836007751152049688974714922888155079701370581912779414599079085855490441216 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G009082F00LogY * q11EdgeS001G009082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G009082F00LogY * q11EdgeS001G009082F00LogP6) / ((1 : Rat) - (q11EdgeS001G009082F00LogY ^ 2))))) = N3.frac (11537621495740722512557415596783463238423754320814730470615351426579293791540510180766924570402851549351499802020674073179929456338822014197956191854750242189955) (218732640829648087148631620579239457758218054802795143008365770963326925674647925649410196085262672546578721864151769705876715076401040573560589869944410394853376) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (218732640829648087148631620579239457758218054802795143008365770963326925674647925649410196085262672546578721864151769705876715076401040573560589869944410394853376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1159065068681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (218732640829648087148631620579239457758218054802795143008365770963326925674647925649410196085262672546578721864151769705876715076401040573560589869944410394853376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((11537621495740722512557415596783463238423754320814730470615351426579293791540510180766924570402851549351499802020674073179929456338822014197956191854750242189955 : Int) * 1159065068681 + (1 : Int) * 218732640829648087148631620579239457758218054802795143008365770963326925674647925649410196085262672546578721864151769705876715076401040573560589869944410394853376) * (218732640829648087148631620579239457758218054802795143008365770963326925674647925649410196085262672546578721864151769705876715076401040573560589869944410394853376 : Int) = (11537621495929437233361281081133647473064810722635010887489397171798095104314887772202797940957730898659428246696982315643143658380866338396128693240673397650051 : Int) * 218732640829648087148631620579239457758218054802795143008365770963326925674647925649410196085262672546578721864151769705876715076401040573560589869944410394853376 * 1159065068681 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G009082F00LogY * q11EdgeS001G009082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G009082F00LogY * q11EdgeS001G009082F00LogP6) / ((1 : Rat) - (q11EdgeS001G009082F00LogY ^ 2))))) + ((q11EdgeS001G009082F00LogUp - q11EdgeS001G009082F00LogDown) / q11EdgeS001G009082F00LogDown)) = N3.frac (11537621495929437233361281081133647473064810722635010887489397171798095104314887772202797940957730898659428246696982315643143658380866338396128693240673397650051) (218732640829648087148631620579239457758218054802795143008365770963326925674647925649410196085262672546578721864151769705876715076401040573560589869944410394853376) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G009082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (218732640829648087148631620579239457758218054802795143008365770963326925674647925649410196085262672546578721864151769705876715076401040573560589869944410394853376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (104299850859474223684612093248004654769047763253591128830130467874206030690502131294922922175055824540414200717998394825876576936913032805233282980892377088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((11537621495929437233361281081133647473064810722635010887489397171798095104314887772202797940957730898659428246696982315643143658380866338396128693240673397650051 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 218732640829648087148631620579239457758218054802795143008365770963326925674647925649410196085262672546578721864151769705876715076401040573560589869944410394853376) * (104299850859474223684612093248004654769047763253591128830130467874206030690502131294922922175055824540414200717998394825876576936913032805233282980892377088000000000000000000000 : Int) = (222387009314744320859568930735874235136128308268634599378548322103656155541615941631871270922713692909208386343869837952188987949944358842627460239965890845110807912185806053727 : Int) * 218732640829648087148631620579239457758218054802795143008365770963326925674647925649410196085262672546578721864151769705876715076401040573560589869944410394853376 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G009082F00LogY * q11EdgeS001G009082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G009082F00LogY * q11EdgeS001G009082F00LogP6) / ((1 : Rat) - (q11EdgeS001G009082F00LogY ^ 2))))) + ((q11EdgeS001G009082F00LogUp - q11EdgeS001G009082F00LogDown) / q11EdgeS001G009082F00LogDown)) + ((q11EdgeS001G009082F00LogK : Rat) * L2.hi)) = N3.frac (222387009314744320859568930735874235136128308268634599378548322103656155541615941631871270922713692909208386343869837952188987949944358842627460239965890845110807912185806053727) (104299850859474223684612093248004654769047763253591128830130467874206030690502131294922922175055824540414200717998394825876576936913032805233282980892377088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (34766616953158074561537364416001551589682587751197042943376822624735343563500710431640974058351941513471400239332798275292192312304344268411094326964125696000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2344366752136 : Int) * 34766616953158074561537364416001551589682587751197042943376822624735343563500710431640974058351941513471400239332798275292192312304344268411094326964125696000000000000000000000 ≤ (74129003104884778222277834201928038786922461448190895610970096838225716996069242621998821629808795029304448235973184391110999273408594074408786165552933989060925366885893234571 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32429252066783746934727916383564034971350312269385807927748907520528959966637634946973435544896631203642357089430928607393180202708313148993662486674541125558478394906007044096 rfl
  have hInt114 : (74129003104884778222277834201928038786922461448190895610970096838225716996069242621998821629808795029304448235973184391110999273408594074408786165552933989060925366885893234571 : Int) * 1099511627776 < ((2344366752136 : Int)+1) * 34766616953158074561537364416001551589682587751197042943376822624735343563500710431640974058351941513471400239332798275292192312304344268411094326964125696000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2337364886374327626809448032437516618332275481811235015627915104206383596863075484667538513455310309829043149901869667899012109596031119417431840289584570441521605093992955903 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G009082F00LogY * q11EdgeS001G009082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G009082F00LogY * q11EdgeS001G009082F00LogP6) / ((1 : Rat) - (q11EdgeS001G009082F00LogY ^ 2))))) + ((q11EdgeS001G009082F00LogK : Rat) * L2.lo))) = N3.frac (2344366752136) 1099511627776 := root129_rdn_cert (2344366752136 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (104299850859474223684612093248004654769047763253591128830130467874206030690502131294922922175055824540414200717998394825876576936913032805233282980892377088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2344366752138 : Int)-1) * 104299850859474223684612093248004654769047763253591128830130467874206030690502131294922922175055824540414200717998394825876576936913032805233282980892377088000000000000000000000 < (222387009314744320859568930735874235136128308268634599378548322103656155541615941631871270922713692909208386343869837952188987949944358842627460239965890845110807912185806053727 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91928770592772466539218036172956595793618050412794295843929333093361895534989715833990847332521414571904488361000285611364535254692506673116310089686861561875680296008681521151 rfl
  have hInt118 : (222387009314744320859568930735874235136128308268634599378548322103656155541615941631871270922713692909208386343869837952188987949944358842627460239965890845110807912185806053727 : Int) * 1099511627776 ≤ (2344366752138 : Int) * 104299850859474223684612093248004654769047763253591128830130467874206030690502131294922922175055824540414200717998394825876576936913032805233282980892377088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12371080266701757145394057075048058975429712840796832986201134780844135155512415460932074842534409968509712356998109214512041682220526132116972891205515526124319703991318478848 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G009082F00LogY * q11EdgeS001G009082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G009082F00LogY * q11EdgeS001G009082F00LogP6) / ((1 : Rat) - (q11EdgeS001G009082F00LogY ^ 2))))) + ((q11EdgeS001G009082F00LogUp - q11EdgeS001G009082F00LogDown) / q11EdgeS001G009082F00LogDown)) + ((q11EdgeS001G009082F00LogK : Rat) * L2.hi))) = N3.frac (2344366752138) 1099511627776 := root129_rup_cert (2344366752138 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G009082F00LogPositive.lo = N3.frac (293045844017) (137438953472) := rfl
  have hBridge121 : q11EdgeS001G009082F00LogPositive.hi = N3.frac (1172183376069) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2344366752136 : Int) * 137438953472 = (293045844017 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G009082F00LogY * q11EdgeS001G009082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G009082F00LogY * q11EdgeS001G009082F00LogP6) / ((1 : Rat) - (q11EdgeS001G009082F00LogY ^ 2))))) + ((q11EdgeS001G009082F00LogK : Rat) * L2.lo))) = q11EdgeS001G009082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2344366752138 : Int) * 549755813888 = (1172183376069 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G009082F00LogY * q11EdgeS001G009082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G009082F00LogY * q11EdgeS001G009082F00LogP6) / ((1 : Rat) - (q11EdgeS001G009082F00LogY ^ 2))))) + ((q11EdgeS001G009082F00LogUp - q11EdgeS001G009082F00LogDown) / q11EdgeS001G009082F00LogDown)) + ((q11EdgeS001G009082F00LogK : Rat) * L2.hi))) = q11EdgeS001G009082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G009082F00LogValue : QI := ⟨((293045844017 : Rat) / 137438953472), ((1172183376069 : Rat) / 549755813888)⟩
theorem q11EdgeS001G009082F00LogValue_exact : logI q11EdgeS001G009082F00LogArgument = q11EdgeS001G009082F00LogValue := by
  refine q11LogI082_exact q11EdgeS001G009082F00LogArgument q11EdgeS001G009082F00LogK q11EdgeS001G009082F00LogPositive q11EdgeS001G009082F00LogValue q11EdgeS001G009082F00LogK_exact q11EdgeS001G009082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082F00LogArgument = N3.frac (211441527779058395058237269192929371537646441) (25072192307138922358311448679890686025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25072192307138922358311448679890686025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25072192307138922358311448679890686024999999 rfl
  have hInt7 : (0 : Int) * 25072192307138922358311448679890686025000000 < (211441527779058395058237269192929371537646441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 211441527779058395058237269192929371537646440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G009082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G009082F00LogPositive.lo = N3.frac (293045844017) (137438953472) := rfl
  have hBridge10 : q11EdgeS001G009082F00LogPositive.hi = N3.frac (1172183376069) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G009082F00LogValue.lo = N3.frac (293045844017) (137438953472) := rfl
  have hBridge12 : q11EdgeS001G009082F00LogValue.hi = N3.frac (1172183376069) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (293045844017 : Int) * 137438953472 = (293045844017 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS001G009082F00LogPositive.lo = q11EdgeS001G009082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1172183376069 : Int) * 549755813888 = (1172183376069 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G009082F00LogPositive.hi = q11EdgeS001G009082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G009082F00AtanMagnitude : Rat := ((14534523466468323063021 : Rat) / 434919971650000000000)
def q11EdgeS001G009082F00AtanReduced : Rat := ((434919971650000000000 : Rat) / 14534523466468323063021)
def q11EdgeS001G009082F00AtanRatio : Rat := ((434919971650000000000 : Rat) / 14534523466468323063021)
def q11EdgeS001G009082F00AtanDown : Rat := ((16450472803 : Rat) / 549755813888)
def q11EdgeS001G009082F00AtanUp : Rat := ((32900945607 : Rat) / 1099511627776)
def q11EdgeS001G009082F00AtanIndex : Nat := 0
theorem q11EdgeS001G009082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G009082F00AtanArgument = q11EdgeS001G009082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G009082F00AtanArgument = N3.frac (14534523466468323063021) (434919971650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (434919971650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434919971649999999999 rfl
  have hInt5 : (0 : Int) * 434919971650000000000 ≤ (14534523466468323063021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14534523466468323063021 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G009082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G009082F00AtanMagnitude = N3.frac (14534523466468323063021) (434919971650000000000) := rfl
  have hInt8 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14534523466468323063021 : Int) * 434919971650000000000 = (14534523466468323063021 : Int) * 434919971650000000000 := rfl
  have hBridge11 : q11EdgeS001G009082F00AtanArgument = q11EdgeS001G009082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G009082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G009082F00AtanMagnitude = q11EdgeS001G009082F00AtanReduced := by
  have hBridge1 : q11EdgeS001G009082F00AtanMagnitude = N3.frac (14534523466468323063021) (434919971650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (434919971650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434919971649999999999 rfl
  have hInt5 : (1 : Int) * 434919971650000000000 < (14534523466468323063021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14099603494818323063020 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G009082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14534523466468323063021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14534523466468323063021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 434919971650000000000 * (14534523466468323063021 : Int) = (434919971650000000000 : Int) * 1 * (14534523466468323063021 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G009082F00AtanMagnitude) = N3.frac (434919971650000000000) (14534523466468323063021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G009082F00AtanReduced = N3.frac (434919971650000000000) (14534523466468323063021) := rfl
  have hInt14 : (14534523466468323063021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (14534523466468323063021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (434919971650000000000 : Int) * 14534523466468323063021 = (434919971650000000000 : Int) * 14534523466468323063021 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G009082F00AtanMagnitude) = q11EdgeS001G009082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G009082F00AtanIndex_exact : atIdx q11EdgeS001G009082F00AtanReduced = q11EdgeS001G009082F00AtanIndex := by
  have hBridge1 : q11EdgeS001G009082F00AtanReduced = N3.frac (434919971650000000000) (14534523466468323063021) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (14534523466468323063021 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14534523466468323063020 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (434919971650000000000 : Int) * 8 < (1 : Int) * 14534523466468323063021 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11055163693268323063020 rfl
  have hBridge13 : q11EdgeS001G009082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G009082F00AtanIndex]
theorem q11EdgeS001G009082F00AtanRatio_exact : (q11EdgeS001G009082F00AtanReduced - (q11EdgeS001G009082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G009082F00AtanReduced * ((q11EdgeS001G009082F00AtanIndex : Rat) / 4)) = q11EdgeS001G009082F00AtanRatio := by
  have hBridge1 : q11EdgeS001G009082F00AtanReduced = N3.frac (434919971650000000000) (14534523466468323063021) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G009082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G009082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G009082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G009082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (14534523466468323063021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14534523466468323063021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((434919971650000000000 : Int) * 1 - (0 : Int) * 14534523466468323063021) * (14534523466468323063021 : Int) = (434919971650000000000 : Int) * 14534523466468323063021 * 1 := rfl
  have hBridge16 : (q11EdgeS001G009082F00AtanReduced - ((q11EdgeS001G009082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (434919971650000000000) (14534523466468323063021) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (14534523466468323063021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (434919971650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 14534523466468323063021 * 1 := rfl
  have hBridge22 : (q11EdgeS001G009082F00AtanReduced * ((q11EdgeS001G009082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G009082F00AtanReduced * ((q11EdgeS001G009082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (14534523466468323063021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14534523466468323063021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (434919971650000000000 : Int) * 1 * (14534523466468323063021 : Int) = (434919971650000000000 : Int) * 14534523466468323063021 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G009082F00AtanReduced - ((q11EdgeS001G009082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G009082F00AtanReduced * ((q11EdgeS001G009082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (434919971650000000000) (14534523466468323063021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G009082F00AtanRatio = N3.frac (434919971650000000000) (14534523466468323063021) := rfl
  have hInt35 : (14534523466468323063021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (14534523466468323063021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (434919971650000000000 : Int) * 14534523466468323063021 = (434919971650000000000 : Int) * 14534523466468323063021 := rfl
  have hBridge38 : ((q11EdgeS001G009082F00AtanReduced - ((q11EdgeS001G009082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G009082F00AtanReduced * ((q11EdgeS001G009082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G009082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G009082F00AtanDown_exact : rdn q11EdgeS001G009082F00AtanRatio = q11EdgeS001G009082F00AtanDown := by
  have hBridge1 : q11EdgeS001G009082F00AtanRatio = N3.frac (434919971650000000000) (14534523466468323063021) := rfl
  have hInt2 : 0 < (14534523466468323063021 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (32900945606 : Int) * 14534523466468323063021 ≤ (434919971650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1778410531910768964274 rfl
  have hInt4 : (434919971650000000000 : Int) * 1099511627776 < ((32900945606 : Int)+1) * 14534523466468323063021 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12756112934557554098746 rfl
  have hBridge5 : (rdn q11EdgeS001G009082F00AtanRatio) = N3.frac (32900945606) 1099511627776 := root129_rdn_cert (32900945606 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G009082F00AtanDown = N3.frac (16450472803) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32900945606 : Int) * 549755813888 = (16450472803 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G009082F00AtanRatio) = q11EdgeS001G009082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G009082F00AtanUp_exact : rup q11EdgeS001G009082F00AtanRatio = q11EdgeS001G009082F00AtanUp := by
  have hBridge1 : q11EdgeS001G009082F00AtanRatio = N3.frac (434919971650000000000) (14534523466468323063021) := rfl
  have hInt2 : 0 < (14534523466468323063021 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((32900945607 : Int)-1) * 14534523466468323063021 < (434919971650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1778410531910768964273 rfl
  have hInt4 : (434919971650000000000 : Int) * 1099511627776 ≤ (32900945607 : Int) * 14534523466468323063021 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12756112934557554098747 rfl
  have hBridge5 : (rup q11EdgeS001G009082F00AtanRatio) = N3.frac (32900945607) 1099511627776 := root129_rup_cert (32900945607 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G009082F00AtanUp = N3.frac (32900945607) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32900945607 : Int) * 1099511627776 = (32900945607 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G009082F00AtanRatio) = q11EdgeS001G009082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G009082F00AtanH0 : Rat := ((8735182355477492853366496427285403599232754856431996281487056079038739745421665640972941335433608027201579018370941506637 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G009082F00AtanH1 : Rat := ((9631798701262797518708040449122994096446834268821491952411886915556429198005677862368174907755547 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G009082F00AtanH2 : Rat := ((19119413337150015967652160512473102684476433920922811782642151393038632637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G009082F00AtanH3 : Rat := ((9036748219511571395895168543324937917604189982575 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G009082F00AtanH4 : Rat := ((3322110441441250046350703 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G009082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G009082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G009082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G009082F00AtanP1 : Rat := ((270618055442242676809 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G009082F00AtanP2 : Rat := ((73234131931340731267668958181189626422481 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G009082F00AtanP3 : Rat := ((19818478375260080777033843842935318232353996915555711774943129 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G009082F00AtanP4 : Rat := ((5363238079737020105980086814345893103131895215686179789881194812714224942702195361 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G009082F00AtanP5 : Rat := ((1451389060012220057323085716871118150034001080077620306688314177277109590892498818236216381169502083049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G009082F00AtanP6 : Rat := ((392772085110651451135864503699263529818237538890445568442419039808232181307787252719628972366882755509704512856291184310641 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G009082F00AtanH6_exact : hsum (-q11EdgeS001G009082F00AtanDown ^ 2) 6 0 = q11EdgeS001G009082F00AtanH6 := by
  have hBridge1 : q11EdgeS001G009082F00AtanDown = N3.frac (16450472803) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16450472803 : Int) * (16450472803 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (270618055442242676809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G009082F00AtanDown * q11EdgeS001G009082F00AtanDown) = N3.frac (270618055442242676809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F00AtanDown ^ 2) = (q11EdgeS001G009082F00AtanDown * q11EdgeS001G009082F00AtanDown) := pow_two q11EdgeS001G009082F00AtanDown
  have hBridge8 : (q11EdgeS001G009082F00AtanDown ^ 2) = N3.frac (270618055442242676809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082F00AtanDown ^ 2)) = N3.frac (-270618055442242676809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (270618055442242676809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G009082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G009082F00AtanH5_exact : hsum (-q11EdgeS001G009082F00AtanDown ^ 2) 5 1 = q11EdgeS001G009082F00AtanH5 := by
  have hBridge1 : q11EdgeS001G009082F00AtanDown = N3.frac (16450472803) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16450472803 : Int) * (16450472803 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (270618055442242676809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G009082F00AtanDown * q11EdgeS001G009082F00AtanDown) = N3.frac (270618055442242676809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F00AtanDown ^ 2) = (q11EdgeS001G009082F00AtanDown * q11EdgeS001G009082F00AtanDown) := pow_two q11EdgeS001G009082F00AtanDown
  have hBridge8 : (q11EdgeS001G009082F00AtanDown ^ 2) = N3.frac (270618055442242676809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082F00AtanDown ^ 2)) = N3.frac (-270618055442242676809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (270618055442242676809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-270618055442242676809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G009082F00AtanDown ^ 2)) * q11EdgeS001G009082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G009082F00AtanDown ^ 2)) * q11EdgeS001G009082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G009082F00AtanDown ^ 2)) * q11EdgeS001G009082F00AtanH6)) = q11EdgeS001G009082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082F00AtanDown ^ 2) 5 0 q11EdgeS001G009082F00AtanH6 q11EdgeS001G009082F00AtanH5 q11EdgeS001G009082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_867c19fb12307c96 : q11EdgeS001G009082F00AtanH4 = N3.frac (3322110441441250046350703) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G009082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F00AtanH4_exact : hsum (-q11EdgeS001G009082F00AtanDown ^ 2) 4 2 = q11EdgeS001G009082F00AtanH4 := by
  have hBridge1 : q11EdgeS001G009082F00AtanDown = N3.frac (16450472803) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16450472803 : Int) * (16450472803 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (270618055442242676809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G009082F00AtanDown * q11EdgeS001G009082F00AtanDown) = N3.frac (270618055442242676809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F00AtanDown ^ 2) = (q11EdgeS001G009082F00AtanDown * q11EdgeS001G009082F00AtanDown) := pow_two q11EdgeS001G009082F00AtanDown
  have hBridge8 : (q11EdgeS001G009082F00AtanDown ^ 2) = N3.frac (270618055442242676809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082F00AtanDown ^ 2)) = N3.frac (-270618055442242676809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (270618055442242676809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082F00AtanH4 = N3.frac (3322110441441250046350703) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_867c19fb12307c96
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-270618055442242676809 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-270618055442242676809 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G009082F00AtanDown ^ 2)) * q11EdgeS001G009082F00AtanH5) = N3.frac (-270618055442242676809) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-270618055442242676809 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3322110441441250046350703 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G009082F00AtanDown ^ 2)) * q11EdgeS001G009082F00AtanH5)) = N3.frac (3322110441441250046350703) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3322110441441250046350703 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3322110441441250046350703 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G009082F00AtanDown ^ 2)) * q11EdgeS001G009082F00AtanH5)) = q11EdgeS001G009082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082F00AtanDown ^ 2) 4 1 q11EdgeS001G009082F00AtanH5 q11EdgeS001G009082F00AtanH4 q11EdgeS001G009082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_eb44523f3a809e1e : q11EdgeS001G009082F00AtanH3 = N3.frac (9036748219511571395895168543324937917604189982575) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G009082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F00AtanH3_exact : hsum (-q11EdgeS001G009082F00AtanDown ^ 2) 3 3 = q11EdgeS001G009082F00AtanH3 := by
  have hBridge1 : q11EdgeS001G009082F00AtanDown = N3.frac (16450472803) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16450472803 : Int) * (16450472803 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (270618055442242676809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G009082F00AtanDown * q11EdgeS001G009082F00AtanDown) = N3.frac (270618055442242676809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F00AtanDown ^ 2) = (q11EdgeS001G009082F00AtanDown * q11EdgeS001G009082F00AtanDown) := pow_two q11EdgeS001G009082F00AtanDown
  have hBridge8 : (q11EdgeS001G009082F00AtanDown ^ 2) = N3.frac (270618055442242676809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082F00AtanDown ^ 2)) = N3.frac (-270618055442242676809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (270618055442242676809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082F00AtanH3 = N3.frac (9036748219511571395895168543324937917604189982575) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_eb44523f3a809e1e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082F00AtanH4 = N3.frac (3322110441441250046350703) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_867c19fb12307c96
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-270618055442242676809 : Int) * (3322110441441250046350703 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-899023067627201498590194158151895216698946727 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082F00AtanDown ^ 2)) * q11EdgeS001G009082F00AtanH4) = N3.frac (-899023067627201498590194158151895216698946727) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-899023067627201498590194158151895216698946727 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9036748219511571395895168543324937917604189982575 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G009082F00AtanDown ^ 2)) * q11EdgeS001G009082F00AtanH4)) = N3.frac (9036748219511571395895168543324937917604189982575) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9036748219511571395895168543324937917604189982575 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9036748219511571395895168543324937917604189982575 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G009082F00AtanDown ^ 2)) * q11EdgeS001G009082F00AtanH4)) = q11EdgeS001G009082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082F00AtanDown ^ 2) 3 2 q11EdgeS001G009082F00AtanH4 q11EdgeS001G009082F00AtanH3 q11EdgeS001G009082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e59d9da689a26f38 : q11EdgeS001G009082F00AtanH2 = N3.frac (19119413337150015967652160512473102684476433920922811782642151393038632637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G009082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F00AtanH2_exact : hsum (-q11EdgeS001G009082F00AtanDown ^ 2) 2 4 = q11EdgeS001G009082F00AtanH2 := by
  have hBridge1 : q11EdgeS001G009082F00AtanDown = N3.frac (16450472803) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16450472803 : Int) * (16450472803 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (270618055442242676809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G009082F00AtanDown * q11EdgeS001G009082F00AtanDown) = N3.frac (270618055442242676809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F00AtanDown ^ 2) = (q11EdgeS001G009082F00AtanDown * q11EdgeS001G009082F00AtanDown) := pow_two q11EdgeS001G009082F00AtanDown
  have hBridge8 : (q11EdgeS001G009082F00AtanDown ^ 2) = N3.frac (270618055442242676809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082F00AtanDown ^ 2)) = N3.frac (-270618055442242676809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (270618055442242676809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082F00AtanH2 = N3.frac (19119413337150015967652160512473102684476433920922811782642151393038632637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e59d9da689a26f38
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082F00AtanH3 = N3.frac (9036748219511571395895168543324937917604189982575) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_eb44523f3a809e1e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-270618055442242676809 : Int) * (9036748219511571395895168543324937917604189982575 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-2445507230685370223396547551762373943608029986699949653673151066603175 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082F00AtanDown ^ 2)) * q11EdgeS001G009082F00AtanH3) = N3.frac (-2445507230685370223396547551762373943608029986699949653673151066603175) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-2445507230685370223396547551762373943608029986699949653673151066603175 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19119413337150015967652160512473102684476433920922811782642151393038632637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G009082F00AtanDown ^ 2)) * q11EdgeS001G009082F00AtanH3)) = N3.frac (19119413337150015967652160512473102684476433920922811782642151393038632637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19119413337150015967652160512473102684476433920922811782642151393038632637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19119413337150015967652160512473102684476433920922811782642151393038632637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G009082F00AtanDown ^ 2)) * q11EdgeS001G009082F00AtanH3)) = q11EdgeS001G009082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082F00AtanDown ^ 2) 2 3 q11EdgeS001G009082F00AtanH3 q11EdgeS001G009082F00AtanH2 q11EdgeS001G009082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0dd617bae162940e : q11EdgeS001G009082F00AtanH1 = N3.frac (9631798701262797518708040449122994096446834268821491952411886915556429198005677862368174907755547) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G009082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F00AtanH1_exact : hsum (-q11EdgeS001G009082F00AtanDown ^ 2) 1 5 = q11EdgeS001G009082F00AtanH1 := by
  have hBridge1 : q11EdgeS001G009082F00AtanDown = N3.frac (16450472803) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16450472803 : Int) * (16450472803 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (270618055442242676809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G009082F00AtanDown * q11EdgeS001G009082F00AtanDown) = N3.frac (270618055442242676809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F00AtanDown ^ 2) = (q11EdgeS001G009082F00AtanDown * q11EdgeS001G009082F00AtanDown) := pow_two q11EdgeS001G009082F00AtanDown
  have hBridge8 : (q11EdgeS001G009082F00AtanDown ^ 2) = N3.frac (270618055442242676809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082F00AtanDown ^ 2)) = N3.frac (-270618055442242676809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (270618055442242676809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082F00AtanH1 = N3.frac (9631798701262797518708040449122994096446834268821491952411886915556429198005677862368174907755547) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0dd617bae162940e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082F00AtanH2 = N3.frac (19119413337150015967652160512473102684476433920922811782642151393038632637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e59d9da689a26f38
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-270618055442242676809 : Int) * (19119413337150015967652160512473102684476433920922811782642151393038632637 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-5174058458496017097623889259164858108336525404812536997617213485226205418696494180736070415333 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082F00AtanDown ^ 2)) * q11EdgeS001G009082F00AtanH2) = N3.frac (-5174058458496017097623889259164858108336525404812536997617213485226205418696494180736070415333) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-5174058458496017097623889259164858108336525404812536997617213485226205418696494180736070415333 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9631798701262797518708040449122994096446834268821491952411886915556429198005677862368174907755547 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G009082F00AtanDown ^ 2)) * q11EdgeS001G009082F00AtanH2)) = N3.frac (9631798701262797518708040449122994096446834268821491952411886915556429198005677862368174907755547) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9631798701262797518708040449122994096446834268821491952411886915556429198005677862368174907755547 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9631798701262797518708040449122994096446834268821491952411886915556429198005677862368174907755547 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G009082F00AtanDown ^ 2)) * q11EdgeS001G009082F00AtanH2)) = q11EdgeS001G009082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082F00AtanDown ^ 2) 1 4 q11EdgeS001G009082F00AtanH2 q11EdgeS001G009082F00AtanH1 q11EdgeS001G009082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_62c659ea45f945c9 : q11EdgeS001G009082F00AtanH0 = N3.frac (8735182355477492853366496427285403599232754856431996281487056079038739745421665640972941335433608027201579018370941506637) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G009082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F00AtanH0_exact : hsum (-q11EdgeS001G009082F00AtanDown ^ 2) 0 6 = q11EdgeS001G009082F00AtanH0 := by
  have hBridge1 : q11EdgeS001G009082F00AtanDown = N3.frac (16450472803) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16450472803 : Int) * (16450472803 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (270618055442242676809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G009082F00AtanDown * q11EdgeS001G009082F00AtanDown) = N3.frac (270618055442242676809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F00AtanDown ^ 2) = (q11EdgeS001G009082F00AtanDown * q11EdgeS001G009082F00AtanDown) := pow_two q11EdgeS001G009082F00AtanDown
  have hBridge8 : (q11EdgeS001G009082F00AtanDown ^ 2) = N3.frac (270618055442242676809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082F00AtanDown ^ 2)) = N3.frac (-270618055442242676809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (270618055442242676809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082F00AtanH0 = N3.frac (8735182355477492853366496427285403599232754856431996281487056079038739745421665640972941335433608027201579018370941506637) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_62c659ea45f945c9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082F00AtanH1 = N3.frac (9631798701262797518708040449122994096446834268821491952411886915556429198005677862368174907755547) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0dd617bae162940e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-270618055442242676809 : Int) * (9631798701262797518708040449122994096446834268821491952411886915556429198005677862368174907755547 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-2606538634946856748503505322444198181728124186421171597157466286791514625555784214286349249670865303698804759498009523 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082F00AtanDown ^ 2)) * q11EdgeS001G009082F00AtanH1) = N3.frac (-2606538634946856748503505322444198181728124186421171597157466286791514625555784214286349249670865303698804759498009523) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-2606538634946856748503505322444198181728124186421171597157466286791514625555784214286349249670865303698804759498009523 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8735182355477492853366496427285403599232754856431996281487056079038739745421665640972941335433608027201579018370941506637 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G009082F00AtanDown ^ 2)) * q11EdgeS001G009082F00AtanH1)) = N3.frac (8735182355477492853366496427285403599232754856431996281487056079038739745421665640972941335433608027201579018370941506637) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8735182355477492853366496427285403599232754856431996281487056079038739745421665640972941335433608027201579018370941506637 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8735182355477492853366496427285403599232754856431996281487056079038739745421665640972941335433608027201579018370941506637 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G009082F00AtanDown ^ 2)) * q11EdgeS001G009082F00AtanH1)) = q11EdgeS001G009082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082F00AtanDown ^ 2) 0 5 q11EdgeS001G009082F00AtanH1 q11EdgeS001G009082F00AtanH0 q11EdgeS001G009082F00AtanH1_exact hBridge33
theorem q11EdgeS001G009082F00AtanP0_exact : (q11EdgeS001G009082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G009082F00AtanP0 := by
  have hBridge1 : q11EdgeS001G009082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G009082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_42be9f426daa7202 : q11EdgeS001G009082F00AtanP1 = N3.frac (270618055442242676809) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G009082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F00AtanP1_exact : (q11EdgeS001G009082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G009082F00AtanP1 := by
  have hBridge1 : q11EdgeS001G009082F00AtanP1 = N3.frac (270618055442242676809) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_42be9f426daa7202
  have hBridge2 : q11EdgeS001G009082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G009082F00AtanDown = N3.frac (16450472803) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16450472803 : Int) * (16450472803 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (270618055442242676809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G009082F00AtanDown * q11EdgeS001G009082F00AtanDown) = N3.frac (270618055442242676809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082F00AtanDown ^ 2) = (q11EdgeS001G009082F00AtanDown * q11EdgeS001G009082F00AtanDown) := pow_two q11EdgeS001G009082F00AtanDown
  have hBridge10 : (q11EdgeS001G009082F00AtanDown ^ 2) = N3.frac (270618055442242676809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (270618055442242676809 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (270618055442242676809 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082F00AtanP0 * (q11EdgeS001G009082F00AtanDown ^ 2)) = N3.frac (270618055442242676809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (270618055442242676809 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (270618055442242676809 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082F00AtanP0 * (q11EdgeS001G009082F00AtanDown ^ 2)) = q11EdgeS001G009082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082F00AtanDown ^ 2) 0 q11EdgeS001G009082F00AtanP0 q11EdgeS001G009082F00AtanP1 q11EdgeS001G009082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_93270ec970a0a9b8 : q11EdgeS001G009082F00AtanP2 = N3.frac (73234131931340731267668958181189626422481) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G009082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F00AtanP2_exact : (q11EdgeS001G009082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G009082F00AtanP2 := by
  have hBridge1 : q11EdgeS001G009082F00AtanP2 = N3.frac (73234131931340731267668958181189626422481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_93270ec970a0a9b8
  have hBridge2 : q11EdgeS001G009082F00AtanP1 = N3.frac (270618055442242676809) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_42be9f426daa7202
  have hBridge3 : q11EdgeS001G009082F00AtanDown = N3.frac (16450472803) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16450472803 : Int) * (16450472803 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (270618055442242676809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G009082F00AtanDown * q11EdgeS001G009082F00AtanDown) = N3.frac (270618055442242676809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082F00AtanDown ^ 2) = (q11EdgeS001G009082F00AtanDown * q11EdgeS001G009082F00AtanDown) := pow_two q11EdgeS001G009082F00AtanDown
  have hBridge10 : (q11EdgeS001G009082F00AtanDown ^ 2) = N3.frac (270618055442242676809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (270618055442242676809 : Int) * (270618055442242676809 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (73234131931340731267668958181189626422481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082F00AtanP1 * (q11EdgeS001G009082F00AtanDown ^ 2)) = N3.frac (73234131931340731267668958181189626422481) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (73234131931340731267668958181189626422481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (73234131931340731267668958181189626422481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082F00AtanP1 * (q11EdgeS001G009082F00AtanDown ^ 2)) = q11EdgeS001G009082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082F00AtanDown ^ 2) 1 q11EdgeS001G009082F00AtanP1 q11EdgeS001G009082F00AtanP2 q11EdgeS001G009082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5105e5c1bef2e054 : q11EdgeS001G009082F00AtanP3 = N3.frac (19818478375260080777033843842935318232353996915555711774943129) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G009082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F00AtanP3_exact : (q11EdgeS001G009082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G009082F00AtanP3 := by
  have hBridge1 : q11EdgeS001G009082F00AtanP3 = N3.frac (19818478375260080777033843842935318232353996915555711774943129) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5105e5c1bef2e054
  have hBridge2 : q11EdgeS001G009082F00AtanP2 = N3.frac (73234131931340731267668958181189626422481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_93270ec970a0a9b8
  have hBridge3 : q11EdgeS001G009082F00AtanDown = N3.frac (16450472803) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16450472803 : Int) * (16450472803 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (270618055442242676809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G009082F00AtanDown * q11EdgeS001G009082F00AtanDown) = N3.frac (270618055442242676809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082F00AtanDown ^ 2) = (q11EdgeS001G009082F00AtanDown * q11EdgeS001G009082F00AtanDown) := pow_two q11EdgeS001G009082F00AtanDown
  have hBridge10 : (q11EdgeS001G009082F00AtanDown ^ 2) = N3.frac (270618055442242676809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (73234131931340731267668958181189626422481 : Int) * (270618055442242676809 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (19818478375260080777033843842935318232353996915555711774943129 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082F00AtanP2 * (q11EdgeS001G009082F00AtanDown ^ 2)) = N3.frac (19818478375260080777033843842935318232353996915555711774943129) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19818478375260080777033843842935318232353996915555711774943129 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (19818478375260080777033843842935318232353996915555711774943129 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082F00AtanP2 * (q11EdgeS001G009082F00AtanDown ^ 2)) = q11EdgeS001G009082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082F00AtanDown ^ 2) 2 q11EdgeS001G009082F00AtanP2 q11EdgeS001G009082F00AtanP3 q11EdgeS001G009082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1ec0865e8aba7545 : q11EdgeS001G009082F00AtanP4 = N3.frac (5363238079737020105980086814345893103131895215686179789881194812714224942702195361) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G009082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F00AtanP4_exact : (q11EdgeS001G009082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G009082F00AtanP4 := by
  have hBridge1 : q11EdgeS001G009082F00AtanP4 = N3.frac (5363238079737020105980086814345893103131895215686179789881194812714224942702195361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1ec0865e8aba7545
  have hBridge2 : q11EdgeS001G009082F00AtanP3 = N3.frac (19818478375260080777033843842935318232353996915555711774943129) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5105e5c1bef2e054
  have hBridge3 : q11EdgeS001G009082F00AtanDown = N3.frac (16450472803) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16450472803 : Int) * (16450472803 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (270618055442242676809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G009082F00AtanDown * q11EdgeS001G009082F00AtanDown) = N3.frac (270618055442242676809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082F00AtanDown ^ 2) = (q11EdgeS001G009082F00AtanDown * q11EdgeS001G009082F00AtanDown) := pow_two q11EdgeS001G009082F00AtanDown
  have hBridge10 : (q11EdgeS001G009082F00AtanDown ^ 2) = N3.frac (270618055442242676809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19818478375260080777033843842935318232353996915555711774943129 : Int) * (270618055442242676809 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (5363238079737020105980086814345893103131895215686179789881194812714224942702195361 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082F00AtanP3 * (q11EdgeS001G009082F00AtanDown ^ 2)) = N3.frac (5363238079737020105980086814345893103131895215686179789881194812714224942702195361) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5363238079737020105980086814345893103131895215686179789881194812714224942702195361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (5363238079737020105980086814345893103131895215686179789881194812714224942702195361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082F00AtanP3 * (q11EdgeS001G009082F00AtanDown ^ 2)) = q11EdgeS001G009082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082F00AtanDown ^ 2) 3 q11EdgeS001G009082F00AtanP3 q11EdgeS001G009082F00AtanP4 q11EdgeS001G009082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_54a34a1da7857fd2 : q11EdgeS001G009082F00AtanP5 = N3.frac (1451389060012220057323085716871118150034001080077620306688314177277109590892498818236216381169502083049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G009082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F00AtanP5_exact : (q11EdgeS001G009082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G009082F00AtanP5 := by
  have hBridge1 : q11EdgeS001G009082F00AtanP5 = N3.frac (1451389060012220057323085716871118150034001080077620306688314177277109590892498818236216381169502083049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_54a34a1da7857fd2
  have hBridge2 : q11EdgeS001G009082F00AtanP4 = N3.frac (5363238079737020105980086814345893103131895215686179789881194812714224942702195361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1ec0865e8aba7545
  have hBridge3 : q11EdgeS001G009082F00AtanDown = N3.frac (16450472803) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16450472803 : Int) * (16450472803 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (270618055442242676809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G009082F00AtanDown * q11EdgeS001G009082F00AtanDown) = N3.frac (270618055442242676809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082F00AtanDown ^ 2) = (q11EdgeS001G009082F00AtanDown * q11EdgeS001G009082F00AtanDown) := pow_two q11EdgeS001G009082F00AtanDown
  have hBridge10 : (q11EdgeS001G009082F00AtanDown ^ 2) = N3.frac (270618055442242676809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5363238079737020105980086814345893103131895215686179789881194812714224942702195361 : Int) * (270618055442242676809 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1451389060012220057323085716871118150034001080077620306688314177277109590892498818236216381169502083049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082F00AtanP4 * (q11EdgeS001G009082F00AtanDown ^ 2)) = N3.frac (1451389060012220057323085716871118150034001080077620306688314177277109590892498818236216381169502083049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1451389060012220057323085716871118150034001080077620306688314177277109590892498818236216381169502083049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1451389060012220057323085716871118150034001080077620306688314177277109590892498818236216381169502083049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082F00AtanP4 * (q11EdgeS001G009082F00AtanDown ^ 2)) = q11EdgeS001G009082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082F00AtanDown ^ 2) 4 q11EdgeS001G009082F00AtanP4 q11EdgeS001G009082F00AtanP5 q11EdgeS001G009082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_15dde0346d36dd63 : q11EdgeS001G009082F00AtanP6 = N3.frac (392772085110651451135864503699263529818237538890445568442419039808232181307787252719628972366882755509704512856291184310641) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G009082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F00AtanP6_exact : (q11EdgeS001G009082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G009082F00AtanP6 := by
  have hBridge1 : q11EdgeS001G009082F00AtanP6 = N3.frac (392772085110651451135864503699263529818237538890445568442419039808232181307787252719628972366882755509704512856291184310641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_15dde0346d36dd63
  have hBridge2 : q11EdgeS001G009082F00AtanP5 = N3.frac (1451389060012220057323085716871118150034001080077620306688314177277109590892498818236216381169502083049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_54a34a1da7857fd2
  have hBridge3 : q11EdgeS001G009082F00AtanDown = N3.frac (16450472803) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16450472803 : Int) * (16450472803 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (270618055442242676809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G009082F00AtanDown * q11EdgeS001G009082F00AtanDown) = N3.frac (270618055442242676809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082F00AtanDown ^ 2) = (q11EdgeS001G009082F00AtanDown * q11EdgeS001G009082F00AtanDown) := pow_two q11EdgeS001G009082F00AtanDown
  have hBridge10 : (q11EdgeS001G009082F00AtanDown ^ 2) = N3.frac (270618055442242676809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1451389060012220057323085716871118150034001080077620306688314177277109590892498818236216381169502083049 : Int) * (270618055442242676809 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (392772085110651451135864503699263529818237538890445568442419039808232181307787252719628972366882755509704512856291184310641 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082F00AtanP5 * (q11EdgeS001G009082F00AtanDown ^ 2)) = N3.frac (392772085110651451135864503699263529818237538890445568442419039808232181307787252719628972366882755509704512856291184310641) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (392772085110651451135864503699263529818237538890445568442419039808232181307787252719628972366882755509704512856291184310641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (392772085110651451135864503699263529818237538890445568442419039808232181307787252719628972366882755509704512856291184310641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082F00AtanP5 * (q11EdgeS001G009082F00AtanDown ^ 2)) = q11EdgeS001G009082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082F00AtanDown ^ 2) 5 q11EdgeS001G009082F00AtanP5 q11EdgeS001G009082F00AtanP6 q11EdgeS001G009082F00AtanP5_exact hBridge19
def q11EdgeS001G009082F00AtanSeries : QI := ⟨((564590250495204888638736347219398378782038947251269783271344399214943965493141743525713643342936375819967111502470959622582443699580451870257406336929132597 : Rat) / (45045 * 2 ^ 507)), ((564590250512370313909219101517357692474899417844217639022507452622638993557894514017350659875127301992938959815068785932376474123374414236021546924582604747 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G009082F00AtanShifted : QI := ⟨((564590250495204888638736347219398378782038947251269783271344399214943965493141743525713643342936375819967111502470959622582443699580451870257406336929132597 : Rat) / (45045 * 2 ^ 507)), ((564590250512370313909219101517357692474899417844217639022507452622638993557894514017350659875127301992938959815068785932376474123374414236021546924582604747 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G009082F00AtanPositive : QI := ⟨((554694503057805361870883574336058661125083438567898718930699423323026866222353431726868914664854593427848956631892837045912111695577290876103807090912714457638944573538721 : Rat) / (859165191650390625 * 2 ^ 507)), ((554694503058132766376896503822426375214192796663541788125313570196971364938093801155202327570013246839347802021263618983997009928288521461981696019004974684255914587274847 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G009082F00AtanValue : QI := ⟨((1694217695135 : Rat) / 1099511627776), ((1694217695137 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_abec33d1a31d7e83 : q11EdgeS001G009082F00AtanSeries.lo = N3.frac (564590250495204888638736347219398378782038947251269783271344399214943965493141743525713643342936375819967111502470959622582443699580451870257406336929132597) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G009082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_27f431342ce01b21 : q11EdgeS001G009082F00AtanSeries.hi = N3.frac (564590250512370313909219101517357692474899417844217639022507452622638993557894514017350659875127301992938959815068785932376474123374414236021546924582604747) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G009082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F00AtanSeries_exact : atser q11EdgeS001G009082F00AtanRatio = q11EdgeS001G009082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G009082F00AtanRatio q11EdgeS001G009082F00AtanDown q11EdgeS001G009082F00AtanUp q11EdgeS001G009082F00AtanH0 q11EdgeS001G009082F00AtanP6 q11EdgeS001G009082F00AtanSeries
    q11EdgeS001G009082F00AtanDown_exact q11EdgeS001G009082F00AtanUp_exact q11EdgeS001G009082F00AtanH0_exact q11EdgeS001G009082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082F00AtanDown = N3.frac (16450472803) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G009082F00AtanUp = N3.frac (32900945607) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G009082F00AtanH0 = N3.frac (8735182355477492853366496427285403599232754856431996281487056079038739745421665640972941335433608027201579018370941506637) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_62c659ea45f945c9
  have hBridge7 : q11EdgeS001G009082F00AtanP6 = N3.frac (392772085110651451135864503699263529818237538890445568442419039808232181307787252719628972366882755509704512856291184310641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_15dde0346d36dd63
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (16450472803 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16450472803 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G009082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (16450472803 : Int) * (8735182355477492853366496427285403599232754856431996281487056079038739745421665640972941335433608027201579018370941506637 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (143697879768027974262932416468455199028056745432500724447599948424762606565454254393784933897465069063642059840366610620435812493511 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G009082F00AtanDown * q11EdgeS001G009082F00AtanH0) = N3.frac (143697879768027974262932416468455199028056745432500724447599948424762606565454254393784933897465069063642059840366610620435812493511) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (16450472803 : Int) * (392772085110651451135864503699263529818237538890445568442419039808232181307787252719628972366882755509704512856291184310641 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (6461286503890372942523022475997827588404696166910929620213889485894697834113119172974344194172243307402092491308781974950860073996723 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G009082F00AtanDown * q11EdgeS001G009082F00AtanP6) = N3.frac (6461286503890372942523022475997827588404696166910929620213889485894697834113119172974344194172243307402092491308781974950860073996723) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (6461286503890372942523022475997827588404696166910929620213889485894697834113119172974344194172243307402092491308781974950860073996723 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (6461286503890372942523022475997827588404696166910929620213889485894697834113119172974344194172243307402092491308781974950860073996723 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G009082F00AtanDown * q11EdgeS001G009082F00AtanP6) / (13 : Rat)) = N3.frac (6461286503890372942523022475997827588404696166910929620213889485894697834113119172974344194172243307402092491308781974950860073996723) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((143697879768027974262932416468455199028056745432500724447599948424762606565454254393784933897465069063642059840366610620435812493511 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (6461286503890372942523022475997827588404696166910929620213889485894697834113119172974344194172243307402092491308781974950860073996723 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (564590250495204888638736347219398378782038947251269783271344399214943965493141743525713643342936375819967111502470959622582443699580451870257406336929132597 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G009082F00AtanDown * q11EdgeS001G009082F00AtanH0) - ((q11EdgeS001G009082F00AtanDown * q11EdgeS001G009082F00AtanP6) / (13 : Rat))) = N3.frac (564590250495204888638736347219398378782038947251269783271344399214943965493141743525713643342936375819967111502470959622582443699580451870257406336929132597) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((143697879768027974262932416468455199028056745432500724447599948424762606565454254393784933897465069063642059840366610620435812493511 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (6461286503890372942523022475997827588404696166910929620213889485894697834113119172974344194172243307402092491308781974950860073996723 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (564590250495204888683513062691358663273723493009934728458988943651636707761223997662963899333340291688679316768084605742878944664350310956666866649726422987 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G009082F00AtanDown * q11EdgeS001G009082F00AtanH0) + ((q11EdgeS001G009082F00AtanDown * q11EdgeS001G009082F00AtanP6) / (13 : Rat))) = N3.frac (564590250495204888683513062691358663273723493009934728458988943651636707761223997662963899333340291688679316768084605742878944664350310956666866649726422987) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((32900945607 : Int) * 549755813888 - (16450472803 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G009082F00AtanUp - q11EdgeS001G009082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((564590250495204888683513062691358663273723493009934728458988943651636707761223997662963899333340291688679316768084605742878944664350310956666866649726422987 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (564590250512370313909219101517357692474899417844217639022507452622638993557894514017350659875127301992938959815068785932376474123374414236021546924582604747 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G009082F00AtanDown * q11EdgeS001G009082F00AtanH0) + ((q11EdgeS001G009082F00AtanDown * q11EdgeS001G009082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G009082F00AtanUp - q11EdgeS001G009082F00AtanDown)) = N3.frac (564590250512370313909219101517357692474899417844217639022507452622638993557894514017350659875127301992938959815068785932376474123374414236021546924582604747) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G009082F00AtanSeries.lo = N3.frac (564590250495204888638736347219398378782038947251269783271344399214943965493141743525713643342936375819967111502470959622582443699580451870257406336929132597) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_abec33d1a31d7e83
  have hBridge52 : q11EdgeS001G009082F00AtanSeries.hi = N3.frac (564590250512370313909219101517357692474899417844217639022507452622638993557894514017350659875127301992938959815068785932376474123374414236021546924582604747) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_27f431342ce01b21
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (564590250495204888638736347219398378782038947251269783271344399214943965493141743525713643342936375819967111502470959622582443699580451870257406336929132597 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (564590250495204888638736347219398378782038947251269783271344399214943965493141743525713643342936375819967111502470959622582443699580451870257406336929132597 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G009082F00AtanDown * q11EdgeS001G009082F00AtanH0) - ((q11EdgeS001G009082F00AtanDown * q11EdgeS001G009082F00AtanP6) / (13 : Rat))) = q11EdgeS001G009082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (564590250512370313909219101517357692474899417844217639022507452622638993557894514017350659875127301992938959815068785932376474123374414236021546924582604747 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (564590250512370313909219101517357692474899417844217639022507452622638993557894514017350659875127301992938959815068785932376474123374414236021546924582604747 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G009082F00AtanDown * q11EdgeS001G009082F00AtanH0) + ((q11EdgeS001G009082F00AtanDown * q11EdgeS001G009082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G009082F00AtanUp - q11EdgeS001G009082F00AtanDown)) = q11EdgeS001G009082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b3c1ae4733a615d2 : q11EdgeS001G009082F00AtanShifted.lo = N3.frac (564590250495204888638736347219398378782038947251269783271344399214943965493141743525713643342936375819967111502470959622582443699580451870257406336929132597) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G009082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5c28c966294e6ec4 : q11EdgeS001G009082F00AtanShifted.hi = N3.frac (564590250512370313909219101517357692474899417844217639022507452622638993557894514017350659875127301992938959815068785932376474123374414236021546924582604747) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G009082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F00AtanShifted_exact : atanS q11EdgeS001G009082F00AtanReduced = q11EdgeS001G009082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G009082F00AtanReduced q11EdgeS001G009082F00AtanRatio q11EdgeS001G009082F00AtanIndex q11EdgeS001G009082F00AtanSeries q11EdgeS001G009082F00AtanShifted
    q11EdgeS001G009082F00AtanIndex_exact q11EdgeS001G009082F00AtanRatio_exact q11EdgeS001G009082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082F00AtanSeries.lo = N3.frac (564590250495204888638736347219398378782038947251269783271344399214943965493141743525713643342936375819967111502470959622582443699580451870257406336929132597) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_abec33d1a31d7e83
  have hBridge5 : q11EdgeS001G009082F00AtanSeries.hi = N3.frac (564590250512370313909219101517357692474899417844217639022507452622638993557894514017350659875127301992938959815068785932376474123374414236021546924582604747) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_27f431342ce01b21
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (564590250495204888638736347219398378782038947251269783271344399214943965493141743525713643342936375819967111502470959622582443699580451870257406336929132597 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (564590250495204888638736347219398378782038947251269783271344399214943965493141743525713643342936375819967111502470959622582443699580451870257406336929132597 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G009082F00AtanSeries.lo) = N3.frac (564590250495204888638736347219398378782038947251269783271344399214943965493141743525713643342936375819967111502470959622582443699580451870257406336929132597) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (564590250512370313909219101517357692474899417844217639022507452622638993557894514017350659875127301992938959815068785932376474123374414236021546924582604747 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (564590250512370313909219101517357692474899417844217639022507452622638993557894514017350659875127301992938959815068785932376474123374414236021546924582604747 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G009082F00AtanSeries.hi) = N3.frac (564590250512370313909219101517357692474899417844217639022507452622638993557894514017350659875127301992938959815068785932376474123374414236021546924582604747) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G009082F00AtanShifted.lo = N3.frac (564590250495204888638736347219398378782038947251269783271344399214943965493141743525713643342936375819967111502470959622582443699580451870257406336929132597) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b3c1ae4733a615d2
  have hBridge17 : q11EdgeS001G009082F00AtanShifted.hi = N3.frac (564590250512370313909219101517357692474899417844217639022507452622638993557894514017350659875127301992938959815068785932376474123374414236021546924582604747) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5c28c966294e6ec4
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (564590250495204888638736347219398378782038947251269783271344399214943965493141743525713643342936375819967111502470959622582443699580451870257406336929132597 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (564590250495204888638736347219398378782038947251269783271344399214943965493141743525713643342936375819967111502470959622582443699580451870257406336929132597 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G009082F00AtanSeries.lo) = q11EdgeS001G009082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (564590250512370313909219101517357692474899417844217639022507452622638993557894514017350659875127301992938959815068785932376474123374414236021546924582604747 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (564590250512370313909219101517357692474899417844217639022507452622638993557894514017350659875127301992938959815068785932376474123374414236021546924582604747 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G009082F00AtanSeries.hi) = q11EdgeS001G009082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G009082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_63b59b99d3fcd052 : q11EdgeS001G009082F00AtanPositive.lo = N3.frac (554694503057805361870883574336058661125083438567898718930699423323026866222353431726868914664854593427848956631892837045912111695577290876103807090912714457638944573538721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G009082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_600c660ab4345fb4 : q11EdgeS001G009082F00AtanPositive.hi = N3.frac (554694503058132766376896503822426375214192796663541788125313570196971364938093801155202327570013246839347802021263618983997009928288521461981696019004974684255914587274847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G009082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F00AtanPositive_exact : atanP q11EdgeS001G009082F00AtanMagnitude = q11EdgeS001G009082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G009082F00AtanMagnitude q11EdgeS001G009082F00AtanReduced q11EdgeS001G009082F00AtanShifted q11EdgeS001G009082F00AtanPositive
    q11EdgeS001G009082F00AtanReduced_exact q11EdgeS001G009082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082F00AtanMagnitude = N3.frac (14534523466468323063021) (434919971650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (434919971650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434919971649999999999 rfl
  have hInt7 : (1 : Int) * 434919971650000000000 < (14534523466468323063021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14099603494818323063020 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G009082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G009082F00AtanShifted.lo = N3.frac (564590250495204888638736347219398378782038947251269783271344399214943965493141743525713643342936375819967111502470959622582443699580451870257406336929132597) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b3c1ae4733a615d2
  have hBridge24 : q11EdgeS001G009082F00AtanShifted.hi = N3.frac (564590250512370313909219101517357692474899417844217639022507452622638993557894514017350659875127301992938959815068785932376474123374414236021546924582604747) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5c28c966294e6ec4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (564590250512370313909219101517357692474899417844217639022507452622638993557894514017350659875127301992938959815068785932376474123374414236021546924582604747 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (554694503057805361870883574336058661125083438567898718930699423323026866222353431726868914664854593427848956631892837045912111695577290876103807090912714457638944573538721 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G009082F00AtanShifted.hi) = N3.frac (554694503057805361870883574336058661125083438567898718930699423323026866222353431726868914664854593427848956631892837045912111695577290876103807090912714457638944573538721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (564590250495204888638736347219398378782038947251269783271344399214943965493141743525713643342936375819967111502470959622582443699580451870257406336929132597 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (554694503058132766376896503822426375214192796663541788125313570196971364938093801155202327570013246839347802021263618983997009928288521461981696019004974684255914587274847 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G009082F00AtanShifted.lo) = N3.frac (554694503058132766376896503822426375214192796663541788125313570196971364938093801155202327570013246839347802021263618983997009928288521461981696019004974684255914587274847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G009082F00AtanPositive.lo = N3.frac (554694503057805361870883574336058661125083438567898718930699423323026866222353431726868914664854593427848956631892837045912111695577290876103807090912714457638944573538721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_63b59b99d3fcd052
  have hBridge46 : q11EdgeS001G009082F00AtanPositive.hi = N3.frac (554694503058132766376896503822426375214192796663541788125313570196971364938093801155202327570013246839347802021263618983997009928288521461981696019004974684255914587274847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_600c660ab4345fb4
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (554694503057805361870883574336058661125083438567898718930699423323026866222353431726868914664854593427848956631892837045912111695577290876103807090912714457638944573538721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (554694503057805361870883574336058661125083438567898718930699423323026866222353431726868914664854593427848956631892837045912111695577290876103807090912714457638944573538721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G009082F00AtanShifted.hi) = q11EdgeS001G009082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (554694503058132766376896503822426375214192796663541788125313570196971364938093801155202327570013246839347802021263618983997009928288521461981696019004974684255914587274847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (554694503058132766376896503822426375214192796663541788125313570196971364938093801155202327570013246839347802021263618983997009928288521461981696019004974684255914587274847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G009082F00AtanShifted.lo) = q11EdgeS001G009082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G009082F00AtanValue_exact : atanI q11EdgeS001G009082F00AtanArgument = q11EdgeS001G009082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G009082F00AtanArgument q11EdgeS001G009082F00AtanMagnitude q11EdgeS001G009082F00AtanPositive q11EdgeS001G009082F00AtanValue
    q11EdgeS001G009082F00AtanMagnitude_exact q11EdgeS001G009082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082F00AtanArgument = N3.frac (14534523466468323063021) (434919971650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (434919971650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434919971649999999999 rfl
  have hInt7 : (0 : Int) * 434919971650000000000 ≤ (14534523466468323063021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14534523466468323063021 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G009082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G009082F00AtanPositive.lo = N3.frac (554694503057805361870883574336058661125083438567898718930699423323026866222353431726868914664854593427848956631892837045912111695577290876103807090912714457638944573538721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_63b59b99d3fcd052
  have hBridge10 : q11EdgeS001G009082F00AtanPositive.hi = N3.frac (554694503058132766376896503822426375214192796663541788125313570196971364938093801155202327570013246839347802021263618983997009928288521461981696019004974684255914587274847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_600c660ab4345fb4
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1694217695135 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (554694503057805361870883574336058661125083438567898718930699423323026866222353431726868914664854593427848956631892837045912111695577290876103807090912714457638944573538721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 192801745063833505607539291669922180916336558038911177544517316437623383913660445684368508204164925445138673946061434920133668495849709617110815220132945742201263275114496 rfl
  have hInt13 : (554694503057805361870883574336058661125083438567898718930699423323026866222353431726868914664854593427848956631892837045912111695577290876103807090912714457638944573538721 : Int) * 1099511627776 < ((1694217695135 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 167183313365565201752675869203122750264324186502128503711036540192968283222688590752928614131822263907551000581589794080379493909202554860641097683342254257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G009082F00AtanPositive.lo) = N3.frac (1694217695135) 1099511627776 := root129_rdn_cert (1694217695135 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1694217695137 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (554694503058132766376896503822426375214192796663541788125313570196971364938093801155202327570013246839347802021263618983997009928288521461981696019004974684255914587274847 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 192801747981908077505797050605676683550670317160673457897221124631066819919768807447587505877488786104069976576076709851251297325473258432607758391265087210190240871350271 rfl
  have hInt17 : (554694503058132766376896503822426375214192796663541788125313570196971364938093801155202327570013246839347802021263618983997009928288521461981696019004974684255914587274847 : Int) * 1099511627776 ≤ (1694217695137 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 167183310447490629854418110267368247629990427380366223358332731999524847216580228989709616458498403248619697951574519149261865079579006045144154512210112789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G009082F00AtanPositive.hi) = N3.frac (1694217695137) 1099511627776 := root129_rup_cert (1694217695137 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G009082F00AtanValue.lo = N3.frac (1694217695135) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G009082F00AtanValue.hi = N3.frac (1694217695137) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1694217695135 : Int) * 1099511627776 = (1694217695135 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G009082F00AtanPositive.lo) = q11EdgeS001G009082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1694217695137 : Int) * 1099511627776 = (1694217695137 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G009082F00AtanPositive.hi) = q11EdgeS001G009082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G009082F00 : EV := ⟨⟨((358102995667 : Rat) / 1099511627776), ((358102995671 : Rat) / 1099511627776)⟩, ⟨((293045844017 : Rat) / 274877906944), ((1172183376069 : Rat) / 1099511627776)⟩, ⟨((1694217695135 : Rat) / 1099511627776), ((1694217695137 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G009082F00AtU_exact : edge q11EdgeS001G009082F00U q11EdgeS001G009082Y = q11EdgeS001G009082F00 := by
  refine q11Edge082_exact q11EdgeS001G009082F00U q11EdgeS001G009082Y q11EdgeS001G009082F00LogArgument q11EdgeS001G009082F00AtanArgument q11EdgeS001G009082F00LogValue q11EdgeS001G009082F00AtanValue q11EdgeS001G009082F00
    q11EdgeS001G009082F00LogArgument_exact q11EdgeS001G009082F00AtanArgument_exact q11EdgeS001G009082F00LogValue_exact q11EdgeS001G009082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082F00U = N3.frac (14534523466468323063021) (5007214026496063645000) := rfl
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
  have hInt18 : (0 : Int) * 5007214026496063645000 ≤ (14534523466468323063021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14534523466468323063021 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G009082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001442805299212729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001442805299212728 rfl
  have hInt22 : (0 : Int) * 1001442805299212729 ≤ (86983994330000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86983994330000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G009082F00LogValue.lo = N3.frac (293045844017) (137438953472) := rfl
  have hBridge25 : q11EdgeS001G009082F00LogValue.hi = N3.frac (1172183376069) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (293045844017 : Int) * (274877906944 : Int) = (293045844017 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F00LogValue.lo) = N3.frac (293045844017) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1172183376069 : Int) * (1099511627776 : Int) = (1172183376069 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F00LogValue.hi) = N3.frac (1172183376069) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G009082F00AtanValue.lo = N3.frac (1694217695135) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G009082F00AtanValue.hi = N3.frac (1694217695137) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((293045844017 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (18167937073 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F00LogValue.lo) - (1 : Rat)) = N3.frac (18167937073) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1376372511223876532992611450880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14534523466468323063021 : Int) * (18167937073 : Int) * (1376372511223876532992611450880000 : Int) = (264062307724838318956800141277533 : Int) * 5007214026496063645000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS001G009082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F00LogValue.lo) - (1 : Rat))) = N3.frac (264062307724838318956800141277533) (1376372511223876532992611450880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8602328195149228331203821568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (86983994330000000 : Int) * (1694217695135 : Int) * (8602328195149228331203821568 : Int) = (1151326737401628973316796875 : Int) * 1001442805299212729 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G009082Y * q11EdgeS001G009082F00AtanValue.lo) = N3.frac (1151326737401628973316796875) (8602328195149228331203821568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1376372511223876532992611450880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8602328195149228331203821568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1376372511223876532992611450880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((264062307724838318956800141277533 : Int) * 8602328195149228331203821568 + (1151326737401628973316796875 : Int) * 1376372511223876532992611450880000) * (1376372511223876532992611450880000 : Int) = (448274585709098954687487641277533 : Int) * 1376372511223876532992611450880000 * 8602328195149228331203821568 := rfl
  have hBridge57 : ((q11EdgeS001G009082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082F00AtanValue.lo)) = N3.frac (448274585709098954687487641277533) (1376372511223876532992611450880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1172183376069 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (72671748293 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F00LogValue.hi) - (1 : Rat)) = N3.frac (72671748293) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5505490044895506131970445803520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14534523466468323063021 : Int) * (72671748293 : Int) * (5505490044895506131970445803520000 : Int) = (1056249230913887799293668888173153 : Int) * 5007214026496063645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G009082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F00LogValue.hi) - (1 : Rat))) = N3.frac (1056249230913887799293668888173153) (5505490044895506131970445803520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8602328195149228331203821568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (86983994330000000 : Int) * (1694217695137 : Int) * (8602328195149228331203821568 : Int) = (1151326737402988098228203125 : Int) * 1001442805299212729 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G009082Y * q11EdgeS001G009082F00AtanValue.hi) = N3.frac (1151326737402988098228203125) (8602328195149228331203821568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5505490044895506131970445803520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8602328195149228331203821568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5505490044895506131970445803520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1056249230913887799293668888173153 : Int) * 8602328195149228331203821568 + (1151326737402988098228203125 : Int) * 5505490044895506131970445803520000) * (5505490044895506131970445803520000 : Int) = (1793098342851800182159718888173153 : Int) * 5505490044895506131970445803520000 * 8602328195149228331203821568 := rfl
  have hBridge77 : ((q11EdgeS001G009082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082F00AtanValue.hi)) = N3.frac (1793098342851800182159718888173153) (5505490044895506131970445803520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1376372511223876532992611450880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (358102995667 : Int) * 1376372511223876532992611450880000 ≤ (448274585709098954687487641277533 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 641651921503480903447853670596608 rfl
  have hInt80 : (448274585709098954687487641277533 : Int) * 1099511627776 < ((358102995667 : Int)+1) * 1376372511223876532992611450880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 734720589720395629544757780283391 rfl
  have hBridge81 : (rdn ((q11EdgeS001G009082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082F00AtanValue.lo))) = N3.frac (358102995667) 1099511627776 := root129_rdn_cert (358102995667 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5505490044895506131970445803520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((358102995671 : Int)-1) * 5505490044895506131970445803520000 < (1793098342851800182159718888173153 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2987414238854827807944139213897727 rfl
  have hInt84 : (1793098342851800182159718888173153 : Int) * 1099511627776 ≤ (358102995671 : Int) * 5505490044895506131970445803520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2518075806040678324026306589622272 rfl
  have hBridge85 : (rup ((q11EdgeS001G009082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082F00AtanValue.hi))) = N3.frac (358102995671) 1099511627776 := root129_rup_cert (358102995671 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G009082F00.g.lo = N3.frac (358102995667) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (358102995667 : Int) * 1099511627776 = (358102995667 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G009082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082F00AtanValue.lo))) = q11EdgeS001G009082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G009082F00.g.hi = N3.frac (358102995671) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (358102995671 : Int) * 1099511627776 = (358102995671 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G009082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082F00AtanValue.hi))) = q11EdgeS001G009082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G009082F00.l.lo = N3.frac (293045844017) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (293045844017 : Int) * 274877906944 = (293045844017 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F00LogValue.lo) = q11EdgeS001G009082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G009082F00.l.hi = N3.frac (1172183376069) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1172183376069 : Int) * 1099511627776 = (1172183376069 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F00LogValue.hi) = q11EdgeS001G009082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G009082F00.a.lo = N3.frac (1694217695135) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1694217695135 : Int) * 1099511627776 = (1694217695135 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G009082F00AtanValue.lo = q11EdgeS001G009082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G009082F00.a.hi = N3.frac (1694217695137) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1694217695137 : Int) * 1099511627776 = (1694217695137 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G009082F00AtanValue.hi = q11EdgeS001G009082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G009082F00_exact : edge (q11EdgeS001G009082X + frequencyEdge 0) q11EdgeS001G009082Y = q11EdgeS001G009082F00 := by
  rw [q11EdgeS001G009082F00U_exact]
  exact q11EdgeS001G009082F00AtU_exact

end Li2Lean.P0.Q11Data
end
