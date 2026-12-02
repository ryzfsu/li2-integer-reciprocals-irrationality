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
def q11EdgeS001G009082F03U : Rat := ((29556165545956513998021 : Rat) / 5007214026496063645000)
def q11EdgeS001G009082F03LogArgument : Rat := ((873756077161726955972874375801300117591916441 : Rat) / 25072192307138922358311448679890686025000000)
def q11EdgeS001G009082F03AtanArgument : Rat := ((29556165545956513998021 : Rat) / 434919971650000000000)
theorem q11EdgeS001G009082F03U_exact : q11EdgeS001G009082X + frequencyEdge 3 = q11EdgeS001G009082F03U := by
  have hBridge1 : q11EdgeS001G009082X = N3.frac (12030916453220291240521) (5007214026496063645000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030916453220291240521 : Int) * 2 + (7 : Int) * 5007214026496063645000) * (5007214026496063645000 : Int) = (29556165545956513998021 : Int) * 5007214026496063645000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G009082X + frequencyEdge 3) = N3.frac (29556165545956513998021) (5007214026496063645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G009082F03U = N3.frac (29556165545956513998021) (5007214026496063645000) := rfl
  have hInt9 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29556165545956513998021 : Int) * 5007214026496063645000 = (29556165545956513998021 : Int) * 5007214026496063645000 := rfl
  have hBridge12 : (q11EdgeS001G009082X + frequencyEdge 3) = q11EdgeS001G009082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G009082F03LogArgument_exact : q11EdgeS001G009082F03U ^ 2 + q11EdgeS001G009082Y ^ 2 = q11EdgeS001G009082F03LogArgument := by
  have hBridge1 : q11EdgeS001G009082F03U = N3.frac (29556165545956513998021) (5007214026496063645000) := rfl
  have hInt2 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29556165545956513998021 : Int) * (29556165545956513998021 : Int) * (25072192307138922358311448679890686025000000 : Int) = (873566921779986919169151875801300117591916441 : Int) * 5007214026496063645000 * 5007214026496063645000 := rfl
  have hBridge6 : (q11EdgeS001G009082F03U * q11EdgeS001G009082F03U) = N3.frac (873566921779986919169151875801300117591916441) (25072192307138922358311448679890686025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F03U ^ 2) = (q11EdgeS001G009082F03U * q11EdgeS001G009082F03U) := pow_two q11EdgeS001G009082F03U
  have hBridge8 : (q11EdgeS001G009082F03U ^ 2) = N3.frac (873566921779986919169151875801300117591916441) (25072192307138922358311448679890686025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((873566921779986919169151875801300117591916441 : Int) * 1002887692285556894332457947195627441 + (7566215269601472148900000000000000 : Int) * 25072192307138922358311448679890686025000000) * (25072192307138922358311448679890686025000000 : Int) = (873756077161726955972874375801300117591916441 : Int) * 25072192307138922358311448679890686025000000 * 1002887692285556894332457947195627441 := rfl
  have hBridge21 : ((q11EdgeS001G009082F03U ^ 2) + (q11EdgeS001G009082Y ^ 2)) = N3.frac (873756077161726955972874375801300117591916441) (25072192307138922358311448679890686025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G009082F03LogArgument = N3.frac (873756077161726955972874375801300117591916441) (25072192307138922358311448679890686025000000) := rfl
  have hInt23 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (873756077161726955972874375801300117591916441 : Int) * 25072192307138922358311448679890686025000000 = (873756077161726955972874375801300117591916441 : Int) * 25072192307138922358311448679890686025000000 := rfl
  have hBridge26 : ((q11EdgeS001G009082F03U ^ 2) + (q11EdgeS001G009082Y ^ 2)) = q11EdgeS001G009082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G009082F03AtanArgument_exact : q11EdgeS001G009082F03U / q11EdgeS001G009082Y = q11EdgeS001G009082F03AtanArgument := by
  have hBridge1 : q11EdgeS001G009082F03U = N3.frac (29556165545956513998021) (5007214026496063645000) := rfl
  have hBridge2 : q11EdgeS001G009082Y = N3.frac (86983994330000000) (1001442805299212729) := rfl
  have hInt3 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (86983994330000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29556165545956513998021 : Int) * 1001442805299212729 * (434919971650000000000 : Int) = (29556165545956513998021 : Int) * 5007214026496063645000 * (86983994330000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G009082F03U / q11EdgeS001G009082Y) = N3.frac (29556165545956513998021) (434919971650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G009082F03AtanArgument = N3.frac (29556165545956513998021) (434919971650000000000) := rfl
  have hInt10 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29556165545956513998021 : Int) * 434919971650000000000 = (29556165545956513998021 : Int) * 434919971650000000000 := rfl
  have hBridge13 : (q11EdgeS001G009082F03U / q11EdgeS001G009082Y) = q11EdgeS001G009082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G009082F03LogK : Int := 5
def q11EdgeS001G009082F03LogDown : Rat := ((598711708991 : Rat) / 549755813888)
def q11EdgeS001G009082F03LogUp : Rat := ((1197423417983 : Rat) / 1099511627776)
def q11EdgeS001G009082F03LogY : Rat := ((48955895103 : Rat) / 1148467522879)
theorem q11EdgeS001G009082F03LogK_exact : logRed q11EdgeS001G009082F03LogArgument = q11EdgeS001G009082F03LogK := by
  have hBridge1 : q11EdgeS001G009082F03LogArgument = N3.frac (873756077161726955972874375801300117591916441) (25072192307138922358311448679890686025000000) := rfl
  have hInt2 : (25072192307138922358311448679890686025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-6714863617745002579811387158190676842066839 : Int) * 873756077161726955972874375801300117591916441 + (234010365804600727342166804315584229503740137 : Int) * 25072192307138922358311448679890686025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G009082F03LogArgument.num = (873756077161726955972874375801300117591916441 : Int) ∧ q11EdgeS001G009082F03LogArgument.den = (25072192307138922358311448679890686025000000 : Nat) := N3.canonical hInt2 (-6714863617745002579811387158190676842066839) (234010365804600727342166804315584229503740137) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 873756077161726955972874375801300117591916441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (873756077161726955972874375801300117591916441 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 873756077161726955972874375801300117591916441 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25072192307138922358311448679890686025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25072192307138922358311448679890686025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25072192307138922358311448679890686025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (802310153828445515465966357756501952800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (873756077161726955972874375801300117591916441 : Int) * 1 * (802310153828445515465966357756501952800000000 : Int) = (873756077161726955972874375801300117591916441 : Int) * 25072192307138922358311448679890686025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G009082F03LogArgument / pow2z (5 : Int)) = N3.frac (873756077161726955972874375801300117591916441) (802310153828445515465966357756501952800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (802310153828445515465966357756501952800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 802310153828445515465966357756501952799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (873756077161726955972874375801300117591916441 : Int) * 3 ≤ (4 : Int) * 802310153828445515465966357756501952800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 587972383828601193945242303622107458424250677 rfl
  have hBridge42 : (q11EdgeS001G009082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (802310153828445515465966357756501952800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 802310153828445515465966357756501952799999999 rfl
  have hInt45 : (2 : Int) * 802310153828445515465966357756501952800000000 ≤ (873756077161726955972874375801300117591916441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1016647923828289836986690411890896447175749323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G009082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G009082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G009082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 873756077161726955972874375801300117591916441 : Int) - (Nat.log2 25072192307138922358311448679890686025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G009082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS001G009082F03LogDown_exact : rdn (q11EdgeS001G009082F03LogArgument / pow2z q11EdgeS001G009082F03LogK) = q11EdgeS001G009082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G009082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G009082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G009082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082F03LogArgument = N3.frac (873756077161726955972874375801300117591916441) (25072192307138922358311448679890686025000000) := rfl
  have hInt10 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (802310153828445515465966357756501952800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (873756077161726955972874375801300117591916441 : Int) * 1 * (802310153828445515465966357756501952800000000 : Int) = (873756077161726955972874375801300117591916441 : Int) * 25072192307138922358311448679890686025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082F03LogArgument / pow2z q11EdgeS001G009082F03LogK) = N3.frac (873756077161726955972874375801300117591916441) (802310153828445515465966357756501952800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (802310153828445515465966357756501952800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1197423417982 : Int) * 802310153828445515465966357756501952800000000 ≤ (873756077161726955972874375801300117591916441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 341231381875311139433451024754624093686665216 rfl
  have hInt18 : (873756077161726955972874375801300117591916441 : Int) * 1099511627776 < ((1197423417982 : Int)+1) * 802310153828445515465966357756501952800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 461078771953134376032515333001877859113334783 rfl
  have hBridge19 : (rdn (q11EdgeS001G009082F03LogArgument / pow2z q11EdgeS001G009082F03LogK)) = N3.frac (1197423417982) 1099511627776 := root129_rdn_cert (1197423417982 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G009082F03LogDown = N3.frac (598711708991) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1197423417982 : Int) * 549755813888 = (598711708991 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G009082F03LogArgument / pow2z q11EdgeS001G009082F03LogK)) = q11EdgeS001G009082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G009082F03LogUp_exact : rup (q11EdgeS001G009082F03LogArgument / pow2z q11EdgeS001G009082F03LogK) = q11EdgeS001G009082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G009082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G009082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G009082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082F03LogArgument = N3.frac (873756077161726955972874375801300117591916441) (25072192307138922358311448679890686025000000) := rfl
  have hInt10 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (802310153828445515465966357756501952800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (873756077161726955972874375801300117591916441 : Int) * 1 * (802310153828445515465966357756501952800000000 : Int) = (873756077161726955972874375801300117591916441 : Int) * 25072192307138922358311448679890686025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082F03LogArgument / pow2z q11EdgeS001G009082F03LogK) = N3.frac (873756077161726955972874375801300117591916441) (802310153828445515465966357756501952800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (802310153828445515465966357756501952800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1197423417983 : Int)-1) * 802310153828445515465966357756501952800000000 < (873756077161726955972874375801300117591916441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 341231381875311139433451024754624093686665215 rfl
  have hInt18 : (873756077161726955972874375801300117591916441 : Int) * 1099511627776 ≤ (1197423417983 : Int) * 802310153828445515465966357756501952800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 461078771953134376032515333001877859113334784 rfl
  have hBridge19 : (rup (q11EdgeS001G009082F03LogArgument / pow2z q11EdgeS001G009082F03LogK)) = N3.frac (1197423417983) 1099511627776 := root129_rup_cert (1197423417983 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G009082F03LogUp = N3.frac (1197423417983) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1197423417983 : Int) * 1099511627776 = (1197423417983 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G009082F03LogArgument / pow2z q11EdgeS001G009082F03LogK)) = q11EdgeS001G009082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G009082F03LogY_exact : logCoordinate q11EdgeS001G009082F03LogDown = q11EdgeS001G009082F03LogY := by
  have hBridge1 : q11EdgeS001G009082F03LogDown = N3.frac (598711708991) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((598711708991 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (48955895103 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G009082F03LogDown - (1 : Rat)) = N3.frac (48955895103) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((598711708991 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1148467522879 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G009082F03LogDown + (1 : Rat)) = N3.frac (1148467522879) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1148467522879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1148467522879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (48955895103 : Int) * 549755813888 * (1148467522879 : Int) = (48955895103 : Int) * 549755813888 * (1148467522879 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G009082F03LogDown - (1 : Rat)) / (q11EdgeS001G009082F03LogDown + (1 : Rat))) = N3.frac (48955895103) (1148467522879) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G009082F03LogDown = ((q11EdgeS001G009082F03LogDown - (1 : Rat)) / (q11EdgeS001G009082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G009082F03LogDown = N3.frac (48955895103) (1148467522879) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G009082F03LogY = N3.frac (48955895103) (1148467522879) := rfl
  have hInt23 : (1148467522879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1148467522879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48955895103 : Int) * 1148467522879 = (48955895103 : Int) * 1148467522879 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G009082F03LogDown = q11EdgeS001G009082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G009082F03LogH0 : Rat := ((1537840059095489880277453205967826758879550331305916916069806799618156467205883740493363271693089301077876865848284245236492 : Rat) / 1536908151058291845328562933106265602806563698172144030763533674996872385586612280444253757147637397223206457442901010992385)
def q11EdgeS001G009082F03LogH1 : Rat := ((1166498865922589592369109077279078062621942595706414861531112107325152506393309630122935635067716769 : Rat) / 3495680498681890806838603634534094396170575948390582102367712354523406053345061315748929681408525955)
def q11EdgeS001G009082F03LogH2 : Rat := ((176916012462835178633797591907642924196290579203536556934756286150986372192 : Rat) / 883431824576613951432938188564804062151488343647532062155147243518923907585)
def q11EdgeS001G009082F03LogH3 : Rat := ((19163808233020490693769991389964087501834041001015 : Rat) / 133957057397387762546872757023165360038459495509837)
def q11EdgeS001G009082F03LogH4 : Rat := ((14530324279174113727360532 : Rat) / 130578787459674812456415459)
def q11EdgeS001G009082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G009082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G009082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G009082F03LogP1 : Rat := ((2396679665335939380609 : Rat) / 1318977651107826388448641)
def q11EdgeS001G009082F03LogP2 : Rat := ((5744073418234790389469426499413958565210881 : Rat) / 1739702044121918994115230610690459221278694746881)
def q11EdgeS001G009082F03LogP3 : Rat := ((13766703957680022788273221519930873924749071271320598698607206529 : Rat) / 2294628115783412860864774515752737823770099593889693667935447385763438721)
def q11EdgeS001G009082F03LogP4 : Rat := ((32994379434071509193961526284964228927191466678386048475212793822782689217336000796161 : Rat) / 3026563202321983382544245571025189953394438050554616538846504203050568011554165641341064659228161)
def q11EdgeS001G009082F03LogP5 : Rat := ((79076958260017505631688441589170046705351709645134919274134031235450919807501996509062077858564457205042049 : Rat) / 3991969223528030767087176449626663903393671943304270209775412142849019183341850079075983784799058174605731058293249379201)
def q11EdgeS001G009082F03LogP6 : Rat := ((189522137858402802669804694783710719516146950312050681669419429117669848936271390523121620445053375366423691167597698252860227841 : Rat) / 5265318189743735577999525344531815751323341394773948207544730961743931843856772194356193621686299928541995192371017697964211549917227850722115841)
theorem q11EdgeS001G009082F03LogH6_exact : hsum (q11EdgeS001G009082F03LogY ^ 2) 6 0 = q11EdgeS001G009082F03LogH6 := by
  have hBridge1 : q11EdgeS001G009082F03LogY = N3.frac (48955895103) (1148467522879) := rfl
  have hInt2 : (1148467522879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148467522879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1318977651107826388448641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48955895103 : Int) * (48955895103 : Int) * (1318977651107826388448641 : Int) = (2396679665335939380609 : Int) * 1148467522879 * 1148467522879 := rfl
  have hBridge6 : (q11EdgeS001G009082F03LogY * q11EdgeS001G009082F03LogY) = N3.frac (2396679665335939380609) (1318977651107826388448641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F03LogY ^ 2) = (q11EdgeS001G009082F03LogY * q11EdgeS001G009082F03LogY) := pow_two q11EdgeS001G009082F03LogY
  have hBridge8 : (q11EdgeS001G009082F03LogY ^ 2) = N3.frac (2396679665335939380609) (1318977651107826388448641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G009082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G009082F03LogH5_exact : hsum (q11EdgeS001G009082F03LogY ^ 2) 5 1 = q11EdgeS001G009082F03LogH5 := by
  have hBridge1 : q11EdgeS001G009082F03LogY = N3.frac (48955895103) (1148467522879) := rfl
  have hInt2 : (1148467522879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148467522879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1318977651107826388448641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48955895103 : Int) * (48955895103 : Int) * (1318977651107826388448641 : Int) = (2396679665335939380609 : Int) * 1148467522879 * 1148467522879 := rfl
  have hBridge6 : (q11EdgeS001G009082F03LogY * q11EdgeS001G009082F03LogY) = N3.frac (2396679665335939380609) (1318977651107826388448641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F03LogY ^ 2) = (q11EdgeS001G009082F03LogY * q11EdgeS001G009082F03LogY) := pow_two q11EdgeS001G009082F03LogY
  have hBridge8 : (q11EdgeS001G009082F03LogY ^ 2) = N3.frac (2396679665335939380609) (1318977651107826388448641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1318977651107826388448641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2396679665335939380609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1318977651107826388448641 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G009082F03LogY ^ 2) * q11EdgeS001G009082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G009082F03LogY ^ 2) * q11EdgeS001G009082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G009082F03LogY ^ 2) * q11EdgeS001G009082F03LogH6)) = q11EdgeS001G009082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082F03LogY ^ 2) 5 0 q11EdgeS001G009082F03LogH6 q11EdgeS001G009082F03LogH5 q11EdgeS001G009082F03LogH6_exact hBridge32
theorem q11EdgeS001G009082F03LogH4_exact : hsum (q11EdgeS001G009082F03LogY ^ 2) 4 2 = q11EdgeS001G009082F03LogH4 := by
  have hBridge1 : q11EdgeS001G009082F03LogY = N3.frac (48955895103) (1148467522879) := rfl
  have hInt2 : (1148467522879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148467522879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1318977651107826388448641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48955895103 : Int) * (48955895103 : Int) * (1318977651107826388448641 : Int) = (2396679665335939380609 : Int) * 1148467522879 * 1148467522879 := rfl
  have hBridge6 : (q11EdgeS001G009082F03LogY * q11EdgeS001G009082F03LogY) = N3.frac (2396679665335939380609) (1318977651107826388448641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F03LogY ^ 2) = (q11EdgeS001G009082F03LogY * q11EdgeS001G009082F03LogY) := pow_two q11EdgeS001G009082F03LogY
  have hBridge8 : (q11EdgeS001G009082F03LogY ^ 2) = N3.frac (2396679665335939380609) (1318977651107826388448641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082F03LogH4 = N3.frac (14530324279174113727360532) (130578787459674812456415459) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1318977651107826388448641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14508754162186090272935051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2396679665335939380609 : Int) * (1 : Int) * (14508754162186090272935051 : Int) = (2396679665335939380609 : Int) * 1318977651107826388448641 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G009082F03LogY ^ 2) * q11EdgeS001G009082F03LogH5) = N3.frac (2396679665335939380609) (14508754162186090272935051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14508754162186090272935051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (130578787459674812456415459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14508754162186090272935051 + (2396679665335939380609 : Int) * 9) * (130578787459674812456415459 : Int) = (14530324279174113727360532 : Int) * 9 * 14508754162186090272935051 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G009082F03LogY ^ 2) * q11EdgeS001G009082F03LogH5)) = N3.frac (14530324279174113727360532) (130578787459674812456415459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (130578787459674812456415459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (130578787459674812456415459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14530324279174113727360532 : Int) * 130578787459674812456415459 = (14530324279174113727360532 : Int) * 130578787459674812456415459 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G009082F03LogY ^ 2) * q11EdgeS001G009082F03LogH5)) = q11EdgeS001G009082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082F03LogY ^ 2) 4 1 q11EdgeS001G009082F03LogH5 q11EdgeS001G009082F03LogH4 q11EdgeS001G009082F03LogH5_exact hBridge32
theorem q11EdgeS001G009082F03LogH3_exact : hsum (q11EdgeS001G009082F03LogY ^ 2) 3 3 = q11EdgeS001G009082F03LogH3 := by
  have hBridge1 : q11EdgeS001G009082F03LogY = N3.frac (48955895103) (1148467522879) := rfl
  have hInt2 : (1148467522879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148467522879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1318977651107826388448641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48955895103 : Int) * (48955895103 : Int) * (1318977651107826388448641 : Int) = (2396679665335939380609 : Int) * 1148467522879 * 1148467522879 := rfl
  have hBridge6 : (q11EdgeS001G009082F03LogY * q11EdgeS001G009082F03LogY) = N3.frac (2396679665335939380609) (1318977651107826388448641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F03LogY ^ 2) = (q11EdgeS001G009082F03LogY * q11EdgeS001G009082F03LogY) := pow_two q11EdgeS001G009082F03LogY
  have hBridge8 : (q11EdgeS001G009082F03LogY ^ 2) = N3.frac (2396679665335939380609) (1318977651107826388448641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082F03LogH3 = N3.frac (19163808233020490693769991389964087501834041001015) (133957057397387762546872757023165360038459495509837) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082F03LogH4 = N3.frac (14530324279174113727360532) (130578787459674812456415459) := rfl
  have hInt19 : (1318977651107826388448641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (130578787459674812456415459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19136722485341108935267536717595051434065642215691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2396679665335939380609 : Int) * (14530324279174113727360532 : Int) * (19136722485341108935267536717595051434065642215691 : Int) = (3869392525625965500350667481290866824056969332 : Int) * 1318977651107826388448641 * 130578787459674812456415459 := rfl
  have hBridge23 : ((q11EdgeS001G009082F03LogY ^ 2) * q11EdgeS001G009082F03LogH4) = N3.frac (3869392525625965500350667481290866824056969332) (19136722485341108935267536717595051434065642215691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19136722485341108935267536717595051434065642215691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (133957057397387762546872757023165360038459495509837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19136722485341108935267536717595051434065642215691 + (3869392525625965500350667481290866824056969332 : Int) * 7) * (133957057397387762546872757023165360038459495509837 : Int) = (19163808233020490693769991389964087501834041001015 : Int) * 7 * 19136722485341108935267536717595051434065642215691 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G009082F03LogY ^ 2) * q11EdgeS001G009082F03LogH4)) = N3.frac (19163808233020490693769991389964087501834041001015) (133957057397387762546872757023165360038459495509837) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (133957057397387762546872757023165360038459495509837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (133957057397387762546872757023165360038459495509837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19163808233020490693769991389964087501834041001015 : Int) * 133957057397387762546872757023165360038459495509837 = (19163808233020490693769991389964087501834041001015 : Int) * 133957057397387762546872757023165360038459495509837 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G009082F03LogY ^ 2) * q11EdgeS001G009082F03LogH4)) = q11EdgeS001G009082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082F03LogY ^ 2) 3 2 q11EdgeS001G009082F03LogH4 q11EdgeS001G009082F03LogH3 q11EdgeS001G009082F03LogH4_exact hBridge32
theorem q11EdgeS001G009082F03LogH2_exact : hsum (q11EdgeS001G009082F03LogY ^ 2) 2 4 = q11EdgeS001G009082F03LogH2 := by
  have hBridge1 : q11EdgeS001G009082F03LogY = N3.frac (48955895103) (1148467522879) := rfl
  have hInt2 : (1148467522879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148467522879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1318977651107826388448641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48955895103 : Int) * (48955895103 : Int) * (1318977651107826388448641 : Int) = (2396679665335939380609 : Int) * 1148467522879 * 1148467522879 := rfl
  have hBridge6 : (q11EdgeS001G009082F03LogY * q11EdgeS001G009082F03LogY) = N3.frac (2396679665335939380609) (1318977651107826388448641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F03LogY ^ 2) = (q11EdgeS001G009082F03LogY * q11EdgeS001G009082F03LogY) := pow_two q11EdgeS001G009082F03LogY
  have hBridge8 : (q11EdgeS001G009082F03LogY ^ 2) = N3.frac (2396679665335939380609) (1318977651107826388448641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082F03LogH2 = N3.frac (176916012462835178633797591907642924196290579203536556934756286150986372192) (883431824576613951432938188564804062151488343647532062155147243518923907585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082F03LogH3 = N3.frac (19163808233020490693769991389964087501834041001015) (133957057397387762546872757023165360038459495509837) := rfl
  have hInt19 : (1318977651107826388448641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (133957057397387762546872757023165360038459495509837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (176686364915322790286587637712960812430297668729506412431029448703784781517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2396679665335939380609 : Int) * (19163808233020490693769991389964087501834041001015 : Int) * (176686364915322790286587637712960812430297668729506412431029448703784781517 : Int) = (45929509502477669441990838936422353198582094806028900745367489440318135 : Int) * 1318977651107826388448641 * 133957057397387762546872757023165360038459495509837 := rfl
  have hBridge23 : ((q11EdgeS001G009082F03LogY ^ 2) * q11EdgeS001G009082F03LogH3) = N3.frac (45929509502477669441990838936422353198582094806028900745367489440318135) (176686364915322790286587637712960812430297668729506412431029448703784781517) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (176686364915322790286587637712960812430297668729506412431029448703784781517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (883431824576613951432938188564804062151488343647532062155147243518923907585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 176686364915322790286587637712960812430297668729506412431029448703784781517 + (45929509502477669441990838936422353198582094806028900745367489440318135 : Int) * 5) * (883431824576613951432938188564804062151488343647532062155147243518923907585 : Int) = (176916012462835178633797591907642924196290579203536556934756286150986372192 : Int) * 5 * 176686364915322790286587637712960812430297668729506412431029448703784781517 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G009082F03LogY ^ 2) * q11EdgeS001G009082F03LogH3)) = N3.frac (176916012462835178633797591907642924196290579203536556934756286150986372192) (883431824576613951432938188564804062151488343647532062155147243518923907585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (883431824576613951432938188564804062151488343647532062155147243518923907585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (883431824576613951432938188564804062151488343647532062155147243518923907585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (176916012462835178633797591907642924196290579203536556934756286150986372192 : Int) * 883431824576613951432938188564804062151488343647532062155147243518923907585 = (176916012462835178633797591907642924196290579203536556934756286150986372192 : Int) * 883431824576613951432938188564804062151488343647532062155147243518923907585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G009082F03LogY ^ 2) * q11EdgeS001G009082F03LogH3)) = q11EdgeS001G009082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082F03LogY ^ 2) 2 3 q11EdgeS001G009082F03LogH3 q11EdgeS001G009082F03LogH2 q11EdgeS001G009082F03LogH3_exact hBridge32
theorem q11EdgeS001G009082F03LogH1_exact : hsum (q11EdgeS001G009082F03LogY ^ 2) 1 5 = q11EdgeS001G009082F03LogH1 := by
  have hBridge1 : q11EdgeS001G009082F03LogY = N3.frac (48955895103) (1148467522879) := rfl
  have hInt2 : (1148467522879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148467522879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1318977651107826388448641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48955895103 : Int) * (48955895103 : Int) * (1318977651107826388448641 : Int) = (2396679665335939380609 : Int) * 1148467522879 * 1148467522879 := rfl
  have hBridge6 : (q11EdgeS001G009082F03LogY * q11EdgeS001G009082F03LogY) = N3.frac (2396679665335939380609) (1318977651107826388448641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F03LogY ^ 2) = (q11EdgeS001G009082F03LogY * q11EdgeS001G009082F03LogY) := pow_two q11EdgeS001G009082F03LogY
  have hBridge8 : (q11EdgeS001G009082F03LogY ^ 2) = N3.frac (2396679665335939380609) (1318977651107826388448641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082F03LogH1 = N3.frac (1166498865922589592369109077279078062621942595706414861531112107325152506393309630122935635067716769) (3495680498681890806838603634534094396170575948390582102367712354523406053345061315748929681408525955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082F03LogH2 = N3.frac (176916012462835178633797591907642924196290579203536556934756286150986372192) (883431824576613951432938188564804062151488343647532062155147243518923907585) := rfl
  have hInt19 : (1318977651107826388448641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (883431824576613951432938188564804062151488343647532062155147243518923907585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1165226832893963602279534544844698132056858649463527367455904118174468684448353771916309893802841985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2396679665335939380609 : Int) * (176916012462835178633797591907642924196290579203536556934756286150986372192 : Int) * (1165226832893963602279534544844698132056858649463527367455904118174468684448353771916309893802841985 : Int) = (424011009541996696524844144793310188361315414295831358402663050227940648318619402208580421624928 : Int) * 1318977651107826388448641 * 883431824576613951432938188564804062151488343647532062155147243518923907585 := rfl
  have hBridge23 : ((q11EdgeS001G009082F03LogY ^ 2) * q11EdgeS001G009082F03LogH2) = N3.frac (424011009541996696524844144793310188361315414295831358402663050227940648318619402208580421624928) (1165226832893963602279534544844698132056858649463527367455904118174468684448353771916309893802841985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1165226832893963602279534544844698132056858649463527367455904118174468684448353771916309893802841985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3495680498681890806838603634534094396170575948390582102367712354523406053345061315748929681408525955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1165226832893963602279534544844698132056858649463527367455904118174468684448353771916309893802841985 + (424011009541996696524844144793310188361315414295831358402663050227940648318619402208580421624928 : Int) * 3) * (3495680498681890806838603634534094396170575948390582102367712354523406053345061315748929681408525955 : Int) = (1166498865922589592369109077279078062621942595706414861531112107325152506393309630122935635067716769 : Int) * 3 * 1165226832893963602279534544844698132056858649463527367455904118174468684448353771916309893802841985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G009082F03LogY ^ 2) * q11EdgeS001G009082F03LogH2)) = N3.frac (1166498865922589592369109077279078062621942595706414861531112107325152506393309630122935635067716769) (3495680498681890806838603634534094396170575948390582102367712354523406053345061315748929681408525955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3495680498681890806838603634534094396170575948390582102367712354523406053345061315748929681408525955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3495680498681890806838603634534094396170575948390582102367712354523406053345061315748929681408525955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1166498865922589592369109077279078062621942595706414861531112107325152506393309630122935635067716769 : Int) * 3495680498681890806838603634534094396170575948390582102367712354523406053345061315748929681408525955 = (1166498865922589592369109077279078062621942595706414861531112107325152506393309630122935635067716769 : Int) * 3495680498681890806838603634534094396170575948390582102367712354523406053345061315748929681408525955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G009082F03LogY ^ 2) * q11EdgeS001G009082F03LogH2)) = q11EdgeS001G009082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082F03LogY ^ 2) 1 4 q11EdgeS001G009082F03LogH2 q11EdgeS001G009082F03LogH1 q11EdgeS001G009082F03LogH2_exact hBridge32
theorem q11EdgeS001G009082F03LogH0_exact : hsum (q11EdgeS001G009082F03LogY ^ 2) 0 6 = q11EdgeS001G009082F03LogH0 := by
  have hBridge1 : q11EdgeS001G009082F03LogY = N3.frac (48955895103) (1148467522879) := rfl
  have hInt2 : (1148467522879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148467522879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1318977651107826388448641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48955895103 : Int) * (48955895103 : Int) * (1318977651107826388448641 : Int) = (2396679665335939380609 : Int) * 1148467522879 * 1148467522879 := rfl
  have hBridge6 : (q11EdgeS001G009082F03LogY * q11EdgeS001G009082F03LogY) = N3.frac (2396679665335939380609) (1318977651107826388448641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F03LogY ^ 2) = (q11EdgeS001G009082F03LogY * q11EdgeS001G009082F03LogY) := pow_two q11EdgeS001G009082F03LogY
  have hBridge8 : (q11EdgeS001G009082F03LogY ^ 2) = N3.frac (2396679665335939380609) (1318977651107826388448641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082F03LogH0 = N3.frac (1537840059095489880277453205967826758879550331305916916069806799618156467205883740493363271693089301077876865848284245236492) (1536908151058291845328562933106265602806563698172144030763533674996872385586612280444253757147637397223206457442901010992385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082F03LogH1 = N3.frac (1166498865922589592369109077279078062621942595706414861531112107325152506393309630122935635067716769) (3495680498681890806838603634534094396170575948390582102367712354523406053345061315748929681408525955) := rfl
  have hInt19 : (1318977651107826388448641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3495680498681890806838603634534094396170575948390582102367712354523406053345061315748929681408525955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1536908151058291845328562933106265602806563698172144030763533674996872385586612280444253757147637397223206457442901010992385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2396679665335939380609 : Int) * (1166498865922589592369109077279078062621942595706414861531112107325152506393309630122935635067716769 : Int) * (1536908151058291845328562933106265602806563698172144030763533674996872385586612280444253757147637397223206457442901010992385 : Int) = (931908037198034948890272861561156072986633133772885306273124621284081619271460049109514545451903854670408405383234244107 : Int) * 1318977651107826388448641 * 3495680498681890806838603634534094396170575948390582102367712354523406053345061315748929681408525955 := rfl
  have hBridge23 : ((q11EdgeS001G009082F03LogY ^ 2) * q11EdgeS001G009082F03LogH1) = N3.frac (931908037198034948890272861561156072986633133772885306273124621284081619271460049109514545451903854670408405383234244107) (1536908151058291845328562933106265602806563698172144030763533674996872385586612280444253757147637397223206457442901010992385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1536908151058291845328562933106265602806563698172144030763533674996872385586612280444253757147637397223206457442901010992385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1536908151058291845328562933106265602806563698172144030763533674996872385586612280444253757147637397223206457442901010992385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1536908151058291845328562933106265602806563698172144030763533674996872385586612280444253757147637397223206457442901010992385 + (931908037198034948890272861561156072986633133772885306273124621284081619271460049109514545451903854670408405383234244107 : Int) * 1) * (1536908151058291845328562933106265602806563698172144030763533674996872385586612280444253757147637397223206457442901010992385 : Int) = (1537840059095489880277453205967826758879550331305916916069806799618156467205883740493363271693089301077876865848284245236492 : Int) * 1 * 1536908151058291845328562933106265602806563698172144030763533674996872385586612280444253757147637397223206457442901010992385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G009082F03LogY ^ 2) * q11EdgeS001G009082F03LogH1)) = N3.frac (1537840059095489880277453205967826758879550331305916916069806799618156467205883740493363271693089301077876865848284245236492) (1536908151058291845328562933106265602806563698172144030763533674996872385586612280444253757147637397223206457442901010992385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1536908151058291845328562933106265602806563698172144030763533674996872385586612280444253757147637397223206457442901010992385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1536908151058291845328562933106265602806563698172144030763533674996872385586612280444253757147637397223206457442901010992385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1537840059095489880277453205967826758879550331305916916069806799618156467205883740493363271693089301077876865848284245236492 : Int) * 1536908151058291845328562933106265602806563698172144030763533674996872385586612280444253757147637397223206457442901010992385 = (1537840059095489880277453205967826758879550331305916916069806799618156467205883740493363271693089301077876865848284245236492 : Int) * 1536908151058291845328562933106265602806563698172144030763533674996872385586612280444253757147637397223206457442901010992385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G009082F03LogY ^ 2) * q11EdgeS001G009082F03LogH1)) = q11EdgeS001G009082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082F03LogY ^ 2) 0 5 q11EdgeS001G009082F03LogH1 q11EdgeS001G009082F03LogH0 q11EdgeS001G009082F03LogH1_exact hBridge32
theorem q11EdgeS001G009082F03LogP0_exact : (q11EdgeS001G009082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G009082F03LogP0 := by
  have hBridge1 : q11EdgeS001G009082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G009082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G009082F03LogP1_exact : (q11EdgeS001G009082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G009082F03LogP1 := by
  have hBridge1 : q11EdgeS001G009082F03LogP1 = N3.frac (2396679665335939380609) (1318977651107826388448641) := rfl
  have hBridge2 : q11EdgeS001G009082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G009082F03LogY = N3.frac (48955895103) (1148467522879) := rfl
  have hInt4 : (1148467522879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148467522879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1318977651107826388448641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (48955895103 : Int) * (48955895103 : Int) * (1318977651107826388448641 : Int) = (2396679665335939380609 : Int) * 1148467522879 * 1148467522879 := rfl
  have hBridge8 : (q11EdgeS001G009082F03LogY * q11EdgeS001G009082F03LogY) = N3.frac (2396679665335939380609) (1318977651107826388448641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082F03LogY ^ 2) = (q11EdgeS001G009082F03LogY * q11EdgeS001G009082F03LogY) := pow_two q11EdgeS001G009082F03LogY
  have hBridge10 : (q11EdgeS001G009082F03LogY ^ 2) = N3.frac (2396679665335939380609) (1318977651107826388448641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1318977651107826388448641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1318977651107826388448641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2396679665335939380609 : Int) * (1318977651107826388448641 : Int) = (2396679665335939380609 : Int) * 1 * 1318977651107826388448641 := rfl
  have hBridge15 : (q11EdgeS001G009082F03LogP0 * (q11EdgeS001G009082F03LogY ^ 2)) = N3.frac (2396679665335939380609) (1318977651107826388448641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1318977651107826388448641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1318977651107826388448641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2396679665335939380609 : Int) * 1318977651107826388448641 = (2396679665335939380609 : Int) * 1318977651107826388448641 := rfl
  have hBridge19 : (q11EdgeS001G009082F03LogP0 * (q11EdgeS001G009082F03LogY ^ 2)) = q11EdgeS001G009082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082F03LogY ^ 2) 0 q11EdgeS001G009082F03LogP0 q11EdgeS001G009082F03LogP1 q11EdgeS001G009082F03LogP0_exact hBridge19
theorem q11EdgeS001G009082F03LogP2_exact : (q11EdgeS001G009082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G009082F03LogP2 := by
  have hBridge1 : q11EdgeS001G009082F03LogP2 = N3.frac (5744073418234790389469426499413958565210881) (1739702044121918994115230610690459221278694746881) := rfl
  have hBridge2 : q11EdgeS001G009082F03LogP1 = N3.frac (2396679665335939380609) (1318977651107826388448641) := rfl
  have hBridge3 : q11EdgeS001G009082F03LogY = N3.frac (48955895103) (1148467522879) := rfl
  have hInt4 : (1148467522879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148467522879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1318977651107826388448641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (48955895103 : Int) * (48955895103 : Int) * (1318977651107826388448641 : Int) = (2396679665335939380609 : Int) * 1148467522879 * 1148467522879 := rfl
  have hBridge8 : (q11EdgeS001G009082F03LogY * q11EdgeS001G009082F03LogY) = N3.frac (2396679665335939380609) (1318977651107826388448641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082F03LogY ^ 2) = (q11EdgeS001G009082F03LogY * q11EdgeS001G009082F03LogY) := pow_two q11EdgeS001G009082F03LogY
  have hBridge10 : (q11EdgeS001G009082F03LogY ^ 2) = N3.frac (2396679665335939380609) (1318977651107826388448641) := hBridge9.trans hBridge8
  have hInt11 : (1318977651107826388448641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1318977651107826388448641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1739702044121918994115230610690459221278694746881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2396679665335939380609 : Int) * (2396679665335939380609 : Int) * (1739702044121918994115230610690459221278694746881 : Int) = (5744073418234790389469426499413958565210881 : Int) * 1318977651107826388448641 * 1318977651107826388448641 := rfl
  have hBridge15 : (q11EdgeS001G009082F03LogP1 * (q11EdgeS001G009082F03LogY ^ 2)) = N3.frac (5744073418234790389469426499413958565210881) (1739702044121918994115230610690459221278694746881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1739702044121918994115230610690459221278694746881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1739702044121918994115230610690459221278694746881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5744073418234790389469426499413958565210881 : Int) * 1739702044121918994115230610690459221278694746881 = (5744073418234790389469426499413958565210881 : Int) * 1739702044121918994115230610690459221278694746881 := rfl
  have hBridge19 : (q11EdgeS001G009082F03LogP1 * (q11EdgeS001G009082F03LogY ^ 2)) = q11EdgeS001G009082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082F03LogY ^ 2) 1 q11EdgeS001G009082F03LogP1 q11EdgeS001G009082F03LogP2 q11EdgeS001G009082F03LogP1_exact hBridge19
theorem q11EdgeS001G009082F03LogP3_exact : (q11EdgeS001G009082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G009082F03LogP3 := by
  have hBridge1 : q11EdgeS001G009082F03LogP3 = N3.frac (13766703957680022788273221519930873924749071271320598698607206529) (2294628115783412860864774515752737823770099593889693667935447385763438721) := rfl
  have hBridge2 : q11EdgeS001G009082F03LogP2 = N3.frac (5744073418234790389469426499413958565210881) (1739702044121918994115230610690459221278694746881) := rfl
  have hBridge3 : q11EdgeS001G009082F03LogY = N3.frac (48955895103) (1148467522879) := rfl
  have hInt4 : (1148467522879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148467522879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1318977651107826388448641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (48955895103 : Int) * (48955895103 : Int) * (1318977651107826388448641 : Int) = (2396679665335939380609 : Int) * 1148467522879 * 1148467522879 := rfl
  have hBridge8 : (q11EdgeS001G009082F03LogY * q11EdgeS001G009082F03LogY) = N3.frac (2396679665335939380609) (1318977651107826388448641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082F03LogY ^ 2) = (q11EdgeS001G009082F03LogY * q11EdgeS001G009082F03LogY) := pow_two q11EdgeS001G009082F03LogY
  have hBridge10 : (q11EdgeS001G009082F03LogY ^ 2) = N3.frac (2396679665335939380609) (1318977651107826388448641) := hBridge9.trans hBridge8
  have hInt11 : (1739702044121918994115230610690459221278694746881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1318977651107826388448641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2294628115783412860864774515752737823770099593889693667935447385763438721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5744073418234790389469426499413958565210881 : Int) * (2396679665335939380609 : Int) * (2294628115783412860864774515752737823770099593889693667935447385763438721 : Int) = (13766703957680022788273221519930873924749071271320598698607206529 : Int) * 1739702044121918994115230610690459221278694746881 * 1318977651107826388448641 := rfl
  have hBridge15 : (q11EdgeS001G009082F03LogP2 * (q11EdgeS001G009082F03LogY ^ 2)) = N3.frac (13766703957680022788273221519930873924749071271320598698607206529) (2294628115783412860864774515752737823770099593889693667935447385763438721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2294628115783412860864774515752737823770099593889693667935447385763438721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2294628115783412860864774515752737823770099593889693667935447385763438721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13766703957680022788273221519930873924749071271320598698607206529 : Int) * 2294628115783412860864774515752737823770099593889693667935447385763438721 = (13766703957680022788273221519930873924749071271320598698607206529 : Int) * 2294628115783412860864774515752737823770099593889693667935447385763438721 := rfl
  have hBridge19 : (q11EdgeS001G009082F03LogP2 * (q11EdgeS001G009082F03LogY ^ 2)) = q11EdgeS001G009082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082F03LogY ^ 2) 2 q11EdgeS001G009082F03LogP2 q11EdgeS001G009082F03LogP3 q11EdgeS001G009082F03LogP2_exact hBridge19
theorem q11EdgeS001G009082F03LogP4_exact : (q11EdgeS001G009082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G009082F03LogP4 := by
  have hBridge1 : q11EdgeS001G009082F03LogP4 = N3.frac (32994379434071509193961526284964228927191466678386048475212793822782689217336000796161) (3026563202321983382544245571025189953394438050554616538846504203050568011554165641341064659228161) := rfl
  have hBridge2 : q11EdgeS001G009082F03LogP3 = N3.frac (13766703957680022788273221519930873924749071271320598698607206529) (2294628115783412860864774515752737823770099593889693667935447385763438721) := rfl
  have hBridge3 : q11EdgeS001G009082F03LogY = N3.frac (48955895103) (1148467522879) := rfl
  have hInt4 : (1148467522879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148467522879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1318977651107826388448641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (48955895103 : Int) * (48955895103 : Int) * (1318977651107826388448641 : Int) = (2396679665335939380609 : Int) * 1148467522879 * 1148467522879 := rfl
  have hBridge8 : (q11EdgeS001G009082F03LogY * q11EdgeS001G009082F03LogY) = N3.frac (2396679665335939380609) (1318977651107826388448641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082F03LogY ^ 2) = (q11EdgeS001G009082F03LogY * q11EdgeS001G009082F03LogY) := pow_two q11EdgeS001G009082F03LogY
  have hBridge10 : (q11EdgeS001G009082F03LogY ^ 2) = N3.frac (2396679665335939380609) (1318977651107826388448641) := hBridge9.trans hBridge8
  have hInt11 : (2294628115783412860864774515752737823770099593889693667935447385763438721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1318977651107826388448641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3026563202321983382544245571025189953394438050554616538846504203050568011554165641341064659228161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13766703957680022788273221519930873924749071271320598698607206529 : Int) * (2396679665335939380609 : Int) * (3026563202321983382544245571025189953394438050554616538846504203050568011554165641341064659228161 : Int) = (32994379434071509193961526284964228927191466678386048475212793822782689217336000796161 : Int) * 2294628115783412860864774515752737823770099593889693667935447385763438721 * 1318977651107826388448641 := rfl
  have hBridge15 : (q11EdgeS001G009082F03LogP3 * (q11EdgeS001G009082F03LogY ^ 2)) = N3.frac (32994379434071509193961526284964228927191466678386048475212793822782689217336000796161) (3026563202321983382544245571025189953394438050554616538846504203050568011554165641341064659228161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3026563202321983382544245571025189953394438050554616538846504203050568011554165641341064659228161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3026563202321983382544245571025189953394438050554616538846504203050568011554165641341064659228161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32994379434071509193961526284964228927191466678386048475212793822782689217336000796161 : Int) * 3026563202321983382544245571025189953394438050554616538846504203050568011554165641341064659228161 = (32994379434071509193961526284964228927191466678386048475212793822782689217336000796161 : Int) * 3026563202321983382544245571025189953394438050554616538846504203050568011554165641341064659228161 := rfl
  have hBridge19 : (q11EdgeS001G009082F03LogP3 * (q11EdgeS001G009082F03LogY ^ 2)) = q11EdgeS001G009082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082F03LogY ^ 2) 3 q11EdgeS001G009082F03LogP3 q11EdgeS001G009082F03LogP4 q11EdgeS001G009082F03LogP3_exact hBridge19
theorem q11EdgeS001G009082F03LogP5_exact : (q11EdgeS001G009082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G009082F03LogP5 := by
  have hBridge1 : q11EdgeS001G009082F03LogP5 = N3.frac (79076958260017505631688441589170046705351709645134919274134031235450919807501996509062077858564457205042049) (3991969223528030767087176449626663903393671943304270209775412142849019183341850079075983784799058174605731058293249379201) := rfl
  have hBridge2 : q11EdgeS001G009082F03LogP4 = N3.frac (32994379434071509193961526284964228927191466678386048475212793822782689217336000796161) (3026563202321983382544245571025189953394438050554616538846504203050568011554165641341064659228161) := rfl
  have hBridge3 : q11EdgeS001G009082F03LogY = N3.frac (48955895103) (1148467522879) := rfl
  have hInt4 : (1148467522879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148467522879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1318977651107826388448641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (48955895103 : Int) * (48955895103 : Int) * (1318977651107826388448641 : Int) = (2396679665335939380609 : Int) * 1148467522879 * 1148467522879 := rfl
  have hBridge8 : (q11EdgeS001G009082F03LogY * q11EdgeS001G009082F03LogY) = N3.frac (2396679665335939380609) (1318977651107826388448641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082F03LogY ^ 2) = (q11EdgeS001G009082F03LogY * q11EdgeS001G009082F03LogY) := pow_two q11EdgeS001G009082F03LogY
  have hBridge10 : (q11EdgeS001G009082F03LogY ^ 2) = N3.frac (2396679665335939380609) (1318977651107826388448641) := hBridge9.trans hBridge8
  have hInt11 : (3026563202321983382544245571025189953394438050554616538846504203050568011554165641341064659228161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1318977651107826388448641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3991969223528030767087176449626663903393671943304270209775412142849019183341850079075983784799058174605731058293249379201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32994379434071509193961526284964228927191466678386048475212793822782689217336000796161 : Int) * (2396679665335939380609 : Int) * (3991969223528030767087176449626663903393671943304270209775412142849019183341850079075983784799058174605731058293249379201 : Int) = (79076958260017505631688441589170046705351709645134919274134031235450919807501996509062077858564457205042049 : Int) * 3026563202321983382544245571025189953394438050554616538846504203050568011554165641341064659228161 * 1318977651107826388448641 := rfl
  have hBridge15 : (q11EdgeS001G009082F03LogP4 * (q11EdgeS001G009082F03LogY ^ 2)) = N3.frac (79076958260017505631688441589170046705351709645134919274134031235450919807501996509062077858564457205042049) (3991969223528030767087176449626663903393671943304270209775412142849019183341850079075983784799058174605731058293249379201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3991969223528030767087176449626663903393671943304270209775412142849019183341850079075983784799058174605731058293249379201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3991969223528030767087176449626663903393671943304270209775412142849019183341850079075983784799058174605731058293249379201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79076958260017505631688441589170046705351709645134919274134031235450919807501996509062077858564457205042049 : Int) * 3991969223528030767087176449626663903393671943304270209775412142849019183341850079075983784799058174605731058293249379201 = (79076958260017505631688441589170046705351709645134919274134031235450919807501996509062077858564457205042049 : Int) * 3991969223528030767087176449626663903393671943304270209775412142849019183341850079075983784799058174605731058293249379201 := rfl
  have hBridge19 : (q11EdgeS001G009082F03LogP4 * (q11EdgeS001G009082F03LogY ^ 2)) = q11EdgeS001G009082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082F03LogY ^ 2) 4 q11EdgeS001G009082F03LogP4 q11EdgeS001G009082F03LogP5 q11EdgeS001G009082F03LogP4_exact hBridge19
theorem q11EdgeS001G009082F03LogP6_exact : (q11EdgeS001G009082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G009082F03LogP6 := by
  have hBridge1 : q11EdgeS001G009082F03LogP6 = N3.frac (189522137858402802669804694783710719516146950312050681669419429117669848936271390523121620445053375366423691167597698252860227841) (5265318189743735577999525344531815751323341394773948207544730961743931843856772194356193621686299928541995192371017697964211549917227850722115841) := rfl
  have hBridge2 : q11EdgeS001G009082F03LogP5 = N3.frac (79076958260017505631688441589170046705351709645134919274134031235450919807501996509062077858564457205042049) (3991969223528030767087176449626663903393671943304270209775412142849019183341850079075983784799058174605731058293249379201) := rfl
  have hBridge3 : q11EdgeS001G009082F03LogY = N3.frac (48955895103) (1148467522879) := rfl
  have hInt4 : (1148467522879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148467522879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1318977651107826388448641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (48955895103 : Int) * (48955895103 : Int) * (1318977651107826388448641 : Int) = (2396679665335939380609 : Int) * 1148467522879 * 1148467522879 := rfl
  have hBridge8 : (q11EdgeS001G009082F03LogY * q11EdgeS001G009082F03LogY) = N3.frac (2396679665335939380609) (1318977651107826388448641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082F03LogY ^ 2) = (q11EdgeS001G009082F03LogY * q11EdgeS001G009082F03LogY) := pow_two q11EdgeS001G009082F03LogY
  have hBridge10 : (q11EdgeS001G009082F03LogY ^ 2) = N3.frac (2396679665335939380609) (1318977651107826388448641) := hBridge9.trans hBridge8
  have hInt11 : (3991969223528030767087176449626663903393671943304270209775412142849019183341850079075983784799058174605731058293249379201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1318977651107826388448641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5265318189743735577999525344531815751323341394773948207544730961743931843856772194356193621686299928541995192371017697964211549917227850722115841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79076958260017505631688441589170046705351709645134919274134031235450919807501996509062077858564457205042049 : Int) * (2396679665335939380609 : Int) * (5265318189743735577999525344531815751323341394773948207544730961743931843856772194356193621686299928541995192371017697964211549917227850722115841 : Int) = (189522137858402802669804694783710719516146950312050681669419429117669848936271390523121620445053375366423691167597698252860227841 : Int) * 3991969223528030767087176449626663903393671943304270209775412142849019183341850079075983784799058174605731058293249379201 * 1318977651107826388448641 := rfl
  have hBridge15 : (q11EdgeS001G009082F03LogP5 * (q11EdgeS001G009082F03LogY ^ 2)) = N3.frac (189522137858402802669804694783710719516146950312050681669419429117669848936271390523121620445053375366423691167597698252860227841) (5265318189743735577999525344531815751323341394773948207544730961743931843856772194356193621686299928541995192371017697964211549917227850722115841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5265318189743735577999525344531815751323341394773948207544730961743931843856772194356193621686299928541995192371017697964211549917227850722115841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5265318189743735577999525344531815751323341394773948207544730961743931843856772194356193621686299928541995192371017697964211549917227850722115841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (189522137858402802669804694783710719516146950312050681669419429117669848936271390523121620445053375366423691167597698252860227841 : Int) * 5265318189743735577999525344531815751323341394773948207544730961743931843856772194356193621686299928541995192371017697964211549917227850722115841 = (189522137858402802669804694783710719516146950312050681669419429117669848936271390523121620445053375366423691167597698252860227841 : Int) * 5265318189743735577999525344531815751323341394773948207544730961743931843856772194356193621686299928541995192371017697964211549917227850722115841 := rfl
  have hBridge19 : (q11EdgeS001G009082F03LogP5 * (q11EdgeS001G009082F03LogY ^ 2)) = q11EdgeS001G009082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082F03LogY ^ 2) 5 q11EdgeS001G009082F03LogP5 q11EdgeS001G009082F03LogP6 q11EdgeS001G009082F03LogP5_exact hBridge19
def q11EdgeS001G009082F03LogPositive : QI := ⟨((3904411852081 : Rat) / 1099511627776), ((3904411852083 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G009082F03LogPositive_exact : logPos q11EdgeS001G009082F03LogArgument q11EdgeS001G009082F03LogK = q11EdgeS001G009082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G009082F03LogArgument q11EdgeS001G009082F03LogK q11EdgeS001G009082F03LogDown q11EdgeS001G009082F03LogUp q11EdgeS001G009082F03LogY q11EdgeS001G009082F03LogH0 q11EdgeS001G009082F03LogP6 q11EdgeS001G009082F03LogPositive
    q11EdgeS001G009082F03LogDown_exact q11EdgeS001G009082F03LogUp_exact q11EdgeS001G009082F03LogY_exact q11EdgeS001G009082F03LogH0_exact q11EdgeS001G009082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082F03LogDown = N3.frac (598711708991) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G009082F03LogUp = N3.frac (1197423417983) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G009082F03LogY = N3.frac (48955895103) (1148467522879) := rfl
  have hBridge7 : q11EdgeS001G009082F03LogH0 = N3.frac (1537840059095489880277453205967826758879550331305916916069806799618156467205883740493363271693089301077876865848284245236492) (1536908151058291845328562933106265602806563698172144030763533674996872385586612280444253757147637397223206457442901010992385) := rfl
  have hBridge8 : q11EdgeS001G009082F03LogP6 = N3.frac (189522137858402802669804694783710719516146950312050681669419429117669848936271390523121620445053375366423691167597698252860227841) (5265318189743735577999525344531815751323341394773948207544730961743931843856772194356193621686299928541995192371017697964211549917227850722115841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (598711708991 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 598711708990 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G009082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1148467522879 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1148467522878 rfl
  have hInt15 : (0 : Int) * 1148467522879 ≤ (48955895103 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48955895103 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G009082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1148467522879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1536908151058291845328562933106265602806563698172144030763533674996872385586612280444253757147637397223206457442901010992385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1765089097138460377937540479649411437729497920641887675131401890728357486747135949027213366121035962276238873233045456678029150482276415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48955895103 : Int) * (1537840059095489880277453205967826758879550331305916916069806799618156467205883740493363271693089301077876865848284245236492 : Int) * (1765089097138460377937540479649411437729497920641887675131401890728357486747135949027213366121035962276238873233045456678029150482276415 : Int) = (75286336618270123639261027687351980400583739831221365546346716707582608462772303904006365796679769033580124678419006622325229779698676 : Int) * 1148467522879 * 1536908151058291845328562933106265602806563698172144030763533674996872385586612280444253757147637397223206457442901010992385 := rfl
  have hBridge21 : (q11EdgeS001G009082F03LogY * q11EdgeS001G009082F03LogH0) = N3.frac (75286336618270123639261027687351980400583739831221365546346716707582608462772303904006365796679769033580124678419006622325229779698676) (1765089097138460377937540479649411437729497920641887675131401890728357486747135949027213366121035962276238873233045456678029150482276415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1765089097138460377937540479649411437729497920641887675131401890728357486747135949027213366121035962276238873233045456678029150482276415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1765089097138460377937540479649411437729497920641887675131401890728357486747135949027213366121035962276238873233045456678029150482276415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (75286336618270123639261027687351980400583739831221365546346716707582608462772303904006365796679769033580124678419006622325229779698676 : Int) * (1765089097138460377937540479649411437729497920641887675131401890728357486747135949027213366121035962276238873233045456678029150482276415 : Int) = (150572673236540247278522055374703960801167479662442731092693433415165216925544607808012731593359538067160249356838013244650459559397352 : Int) * 1 * 1765089097138460377937540479649411437729497920641887675131401890728357486747135949027213366121035962276238873233045456678029150482276415 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G009082F03LogY * q11EdgeS001G009082F03LogH0)) = N3.frac (150572673236540247278522055374703960801167479662442731092693433415165216925544607808012731593359538067160249356838013244650459559397352) (1765089097138460377937540479649411437729497920641887675131401890728357486747135949027213366121035962276238873233045456678029150482276415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1148467522879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (5265318189743735577999525344531815751323341394773948207544730961743931843856772194356193621686299928541995192371017697964211549917227850722115841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6047046938544728503073096162672233463926352157829277134081539346222548718623994175720862832889364533743659928706669774293227039927759927205457571294955826239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48955895103 : Int) * (189522137858402802669804694783710719516146950312050681669419429117669848936271390523121620445053375366423691167597698252860227841 : Int) * (6047046938544728503073096162672233463926352157829277134081539346222548718623994175720862832889364533743659928706669774293227039927759927205457571294955826239 : Int) = (9278225900692272674624166983328273257729145014210106288627742494794788968309958326389890346619413219674722413054980508171271683904676162623 : Int) * 1148467522879 * 5265318189743735577999525344531815751323341394773948207544730961743931843856772194356193621686299928541995192371017697964211549917227850722115841 := rfl
  have hBridge31 : (q11EdgeS001G009082F03LogY * q11EdgeS001G009082F03LogP6) = N3.frac (9278225900692272674624166983328273257729145014210106288627742494794788968309958326389890346619413219674722413054980508171271683904676162623) (6047046938544728503073096162672233463926352157829277134081539346222548718623994175720862832889364533743659928706669774293227039927759927205457571294955826239) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1148467522879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1148467522879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1318977651107826388448641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (48955895103 : Int) * (48955895103 : Int) * (1318977651107826388448641 : Int) = (2396679665335939380609 : Int) * 1148467522879 * 1148467522879 := rfl
  have hBridge36 : (q11EdgeS001G009082F03LogY * q11EdgeS001G009082F03LogY) = N3.frac (2396679665335939380609) (1318977651107826388448641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G009082F03LogY ^ 2) = (q11EdgeS001G009082F03LogY * q11EdgeS001G009082F03LogY) := pow_two q11EdgeS001G009082F03LogY
  have hBridge38 : (q11EdgeS001G009082F03LogY ^ 2) = N3.frac (2396679665335939380609) (1318977651107826388448641) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1318977651107826388448641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1318977651107826388448641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1318977651107826388448641 - (2396679665335939380609 : Int) * 1) * (1318977651107826388448641 : Int) = (1316580971442490449068032 : Int) * 1 * 1318977651107826388448641 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G009082F03LogY ^ 2)) = N3.frac (1316580971442490449068032) (1318977651107826388448641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (6047046938544728503073096162672233463926352157829277134081539346222548718623994175720862832889364533743659928706669774293227039927759927205457571294955826239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1318977651107826388448641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6036059008293772865111476652746606668810385951374927929814135329869989236568943516915684236569573868097371212898221340971479226220577445433271952158624841728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1316580971442490449068032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (9278225900692272674624166983328273257729145014210106288627742494794788968309958326389890346619413219674722413054980508171271683904676162623 : Int) * 1318977651107826388448641 * (6036059008293772865111476652746606668810385951374927929814135329869989236568943516915684236569573868097371212898221340971479226220577445433271952158624841728 : Int) = (9278225900692272674624166983328273257729145014210106288627742494794788968309958326389890346619413219674722413054980508171271683904676162623 : Int) * 6047046938544728503073096162672233463926352157829277134081539346222548718623994175720862832889364533743659928706669774293227039927759927205457571294955826239 * (1316580971442490449068032 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G009082F03LogY * q11EdgeS001G009082F03LogP6) / ((1 : Rat) - (q11EdgeS001G009082F03LogY ^ 2))) = N3.frac (9278225900692272674624166983328273257729145014210106288627742494794788968309958326389890346619413219674722413054980508171271683904676162623) (6036059008293772865111476652746606668810385951374927929814135329869989236568943516915684236569573868097371212898221340971479226220577445433271952158624841728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6036059008293772865111476652746606668810385951374927929814135329869989236568943516915684236569573868097371212898221340971479226220577445433271952158624841728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3018029504146886432555738326373303334405192975687463964907067664934994618284471758457842118284786934048685606449110670485739613110288722716635976079312420864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (9278225900692272674624166983328273257729145014210106288627742494794788968309958326389890346619413219674722413054980508171271683904676162623 : Int) * (3018029504146886432555738326373303334405192975687463964907067664934994618284471758457842118284786934048685606449110670485739613110288722716635976079312420864 : Int) = (9278225900692272674624166983328273257729145014210106288627742494794788968309958326389890346619413219674722413054980508171271683904676162623 : Int) * 1 * 6036059008293772865111476652746606668810385951374927929814135329869989236568943516915684236569573868097371212898221340971479226220577445433271952158624841728 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G009082F03LogY * q11EdgeS001G009082F03LogP6) / ((1 : Rat) - (q11EdgeS001G009082F03LogY ^ 2)))) = N3.frac (9278225900692272674624166983328273257729145014210106288627742494794788968309958326389890346619413219674722413054980508171271683904676162623) (3018029504146886432555738326373303334405192975687463964907067664934994618284471758457842118284786934048685606449110670485739613110288722716635976079312420864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS001G009082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G009082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G009082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G009082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1197423417983 : Int) * 549755813888 - (598711708991 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS001G009082F03LogUp - q11EdgeS001G009082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1197423417982 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (598711708991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1197423417982 : Int) = (1 : Int) * 1099511627776 * (598711708991 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G009082F03LogUp - q11EdgeS001G009082F03LogDown) / q11EdgeS001G009082F03LogDown) = N3.frac (1) (1197423417982) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1765089097138460377937540479649411437729497920641887675131401890728357486747135949027213366121035962276238873233045456678029150482276415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (3018029504146886432555738326373303334405192975687463964907067664934994618284471758457842118284786934048685606449110670485739613110288722716635976079312420864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (105631032645141025139450841423065616704181754149061238771747368272724811639956511546024474139967542691703996225718873467000886458860105295082259162775934730240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((150572673236540247278522055374703960801167479662442731092693433415165216925544607808012731593359538067160249356838013244650459559397352 : Int) * 3018029504146886432555738326373303334405192975687463964907067664934994618284471758457842118284786934048685606449110670485739613110288722716635976079312420864 - (9278225900692272674624166983328273257729145014210106288627742494794788968309958326389890346619413219674722413054980508171271683904676162623 : Int) * 1765089097138460377937540479649411437729497920641887675131401890728357486747135949027213366121035962276238873233045456678029150482276415) * (105631032645141025139450841423065616704181754149061238771747368272724811639956511546024474139967542691703996225718873467000886458860105295082259162775934730240 : Int) = (9010959836475310640732430404889368569570294203321366015623919505621259410673800607653055966329767119055209408518613854748216560686833590666533268819787428707 : Int) * 1765089097138460377937540479649411437729497920641887675131401890728357486747135949027213366121035962276238873233045456678029150482276415 * 3018029504146886432555738326373303334405192975687463964907067664934994618284471758457842118284786934048685606449110670485739613110288722716635976079312420864 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G009082F03LogY * q11EdgeS001G009082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G009082F03LogY * q11EdgeS001G009082F03LogP6) / ((1 : Rat) - (q11EdgeS001G009082F03LogY ^ 2))))) = N3.frac (9010959836475310640732430404889368569570294203321366015623919505621259410673800607653055966329767119055209408518613854748216560686833590666533268819787428707) (105631032645141025139450841423065616704181754149061238771747368272724811639956511546024474139967542691703996225718873467000886458860105295082259162775934730240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G009082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (105631032645141025139450841423065616704181754149061238771747368272724811639956511546024474139967542691703996225718873467000886458860105295082259162775934730240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2014752056982822897709862545453369459231982310277199531016299596266266091155176382942666514205313543161468433870675534572618226220323663617749388938444800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((9010959836475310640732430404889368569570294203321366015623919505621259410673800607653055966329767119055209408518613854748216560686833590666533268819787428707 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 105631032645141025139450841423065616704181754149061238771747368272724811639956511546024474139967542691703996225718873467000886458860105295082259162775934730240) * (2014752056982822897709862545453369459231982310277199531016299596266266091155176382942666514205313543161468433870675534572618226220323663617749388938444800000000000000000000 : Int) = (7154468958369265142859140667468392358920861557260164889323239781943542781031430713436451693766592802110110942758059939667099532635967028154597240547494250415732466160357783 : Int) * 105631032645141025139450841423065616704181754149061238771747368272724811639956511546024474139967542691703996225718873467000886458860105295082259162775934730240 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G009082F03LogY * q11EdgeS001G009082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G009082F03LogY * q11EdgeS001G009082F03LogP6) / ((1 : Rat) - (q11EdgeS001G009082F03LogY ^ 2))))) + ((q11EdgeS001G009082F03LogK : Rat) * L2.lo)) = N3.frac (7154468958369265142859140667468392358920861557260164889323239781943542781031430713436451693766592802110110942758059939667099532635967028154597240547494250415732466160357783) (2014752056982822897709862545453369459231982310277199531016299596266266091155176382942666514205313543161468433870675534572618226220323663617749388938444800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1765089097138460377937540479649411437729497920641887675131401890728357486747135949027213366121035962276238873233045456678029150482276415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (3018029504146886432555738326373303334405192975687463964907067664934994618284471758457842118284786934048685606449110670485739613110288722716635976079312420864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (105631032645141025139450841423065616704181754149061238771747368272724811639956511546024474139967542691703996225718873467000886458860105295082259162775934730240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((150572673236540247278522055374703960801167479662442731092693433415165216925544607808012731593359538067160249356838013244650459559397352 : Int) * 3018029504146886432555738326373303334405192975687463964907067664934994618284471758457842118284786934048685606449110670485739613110288722716635976079312420864 + (9278225900692272674624166983328273257729145014210106288627742494794788968309958326389890346619413219674722413054980508171271683904676162623 : Int) * 1765089097138460377937540479649411437729497920641887675131401890728357486747135949027213366121035962276238873233045456678029150482276415) * (105631032645141025139450841423065616704181754149061238771747368272724811639956511546024474139967542691703996225718873467000886458860105295082259162775934730240 : Int) = (9010959836475311290208243453348455793261983036300494056664070500328699614615775243288283748026849966347533671877539231978785474535469162655551142147118812317 : Int) * 1765089097138460377937540479649411437729497920641887675131401890728357486747135949027213366121035962276238873233045456678029150482276415 * 3018029504146886432555738326373303334405192975687463964907067664934994618284471758457842118284786934048685606449110670485739613110288722716635976079312420864 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G009082F03LogY * q11EdgeS001G009082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G009082F03LogY * q11EdgeS001G009082F03LogP6) / ((1 : Rat) - (q11EdgeS001G009082F03LogY ^ 2))))) = N3.frac (9010959836475311290208243453348455793261983036300494056664070500328699614615775243288283748026849966347533671877539231978785474535469162655551142147118812317) (105631032645141025139450841423065616704181754149061238771747368272724811639956511546024474139967542691703996225718873467000886458860105295082259162775934730240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (105631032645141025139450841423065616704181754149061238771747368272724811639956511546024474139967542691703996225718873467000886458860105295082259162775934730240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1197423417982 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (105631032645141025139450841423065616704181754149061238771747368272724811639956511546024474139967542691703996225718873467000886458860105295082259162775934730240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((9010959836475311290208243453348455793261983036300494056664070500328699614615775243288283748026849966347533671877539231978785474535469162655551142147118812317 : Int) * 1197423417982 + (1 : Int) * 105631032645141025139450841423065616704181754149061238771747368272724811639956511546024474139967542691703996225718873467000886458860105295082259162775934730240) * (105631032645141025139450841423065616704181754149061238771747368272724811639956511546024474139967542691703996225718873467000886458860105295082259162775934730240 : Int) = (9010959836563526562315715214884846033736401953195871907586623645258385067687028898856291920509617145070488421964711138054943380256644668145657787442328980637 : Int) * 105631032645141025139450841423065616704181754149061238771747368272724811639956511546024474139967542691703996225718873467000886458860105295082259162775934730240 * 1197423417982 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G009082F03LogY * q11EdgeS001G009082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G009082F03LogY * q11EdgeS001G009082F03LogP6) / ((1 : Rat) - (q11EdgeS001G009082F03LogY ^ 2))))) + ((q11EdgeS001G009082F03LogUp - q11EdgeS001G009082F03LogDown) / q11EdgeS001G009082F03LogDown)) = N3.frac (9010959836563526562315715214884846033736401953195871907586623645258385067687028898856291920509617145070488421964711138054943380256644668145657787442328980637) (105631032645141025139450841423065616704181754149061238771747368272724811639956511546024474139967542691703996225718873467000886458860105295082259162775934730240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G009082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (105631032645141025139450841423065616704181754149061238771747368272724811639956511546024474139967542691703996225718873467000886458860105295082259162775934730240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (2014752056982822897709862545453369459231982310277199531016299596266266091155176382942666514205313543161468433870675534572618226220323663617749388938444800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((9010959836563526562315715214884846033736401953195871907586623645258385067687028898856291920509617145070488421964711138054943380256644668145657787442328980637 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 105631032645141025139450841423065616704181754149061238771747368272724811639956511546024474139967542691703996225718873467000886458860105295082259162775934730240) * (2014752056982822897709862545453369459231982310277199531016299596266266091155176382942666514205313543161468433870675534572618226220323663617749388938444800000000000000000000 : Int) = (7154468958370947728043456157680283201165264670758658731934240089224701835804226679252317401400176492443389625164407881957696433589229461107747588274637386981997787812081257 : Int) * 105631032645141025139450841423065616704181754149061238771747368272724811639956511546024474139967542691703996225718873467000886458860105295082259162775934730240 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G009082F03LogY * q11EdgeS001G009082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G009082F03LogY * q11EdgeS001G009082F03LogP6) / ((1 : Rat) - (q11EdgeS001G009082F03LogY ^ 2))))) + ((q11EdgeS001G009082F03LogUp - q11EdgeS001G009082F03LogDown) / q11EdgeS001G009082F03LogDown)) + ((q11EdgeS001G009082F03LogK : Rat) * L2.hi)) = N3.frac (7154468958370947728043456157680283201165264670758658731934240089224701835804226679252317401400176492443389625164407881957696433589229461107747588274637386981997787812081257) (2014752056982822897709862545453369459231982310277199531016299596266266091155176382942666514205313543161468433870675534572618226220323663617749388938444800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2014752056982822897709862545453369459231982310277199531016299596266266091155176382942666514205313543161468433870675534572618226220323663617749388938444800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3904411852081 : Int) * 2014752056982822897709862545453369459231982310277199531016299596266266091155176382942666514205313543161468433870675534572618226220323663617749388938444800000000000000000000 ≤ (7154468958369265142859140667468392358920861557260164889323239781943542781031430713436451693766592802110110942758059939667099532635967028154597240547494250415732466160357783 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1145896863011303495207915445011449689036306780623344813559474714611725853266934981790177511071830335241707631857883254949991341078304841993956640819339787305822628880580608 rfl
  have hInt114 : (7154468958369265142859140667468392358920861557260164889323239781943542781031430713436451693766592802110110942758059939667099532635967028154597240547494250415732466160357783 : Int) * 1099511627776 < ((3904411852081 : Int)+1) * 2014752056982822897709862545453369459231982310277199531016299596266266091155176382942666514205313543161468433870675534572618226220323663617749388938444800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 868855193971519402501947100441919770195675529653854717456824881654540237888241401152489003133483207919760802012792279622626885142018821623792748119105012694177371119419391 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G009082F03LogY * q11EdgeS001G009082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G009082F03LogY * q11EdgeS001G009082F03LogP6) / ((1 : Rat) - (q11EdgeS001G009082F03LogY ^ 2))))) + ((q11EdgeS001G009082F03LogK : Rat) * L2.lo))) = N3.frac (3904411852081) 1099511627776 := root129_rdn_cert (3904411852081 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2014752056982822897709862545453369459231982310277199531016299596266266091155176382942666514205313543161468433870675534572618226220323663617749388938444800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3904411852083 : Int)-1) * 2014752056982822897709862545453369459231982310277199531016299596266266091155176382942666514205313543161468433870675534572618226220323663617749388938444800000000000000000000 < (7154468958370947728043456157680283201165264670758658731934240089224701835804226679252317401400176492443389625164407881957696433589229461107747588274637386981997787812081257 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 981166780906986224705548006529372778055767483880243104886552327543893979040314685667223319534876827724397901349516306159996868886382755107779236001546085692516482450194431 rfl
  have hInt118 : (7154468958370947728043456157680283201165264670758658731934240089224701835804226679252317401400176492443389625164407881957696433589229461107747588274637386981997787812081257 : Int) * 1099511627776 ≤ (3904411852083 : Int) * 2014752056982822897709862545453369459231982310277199531016299596266266091155176382942666514205313543161468433870675534572618226220323663617749388938444800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1033585276075836673004314538923996681176214826396956426129747268722372112114861697275443194670436715437070532521159228412621357333940908509970152936898714307483517549805568 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G009082F03LogY * q11EdgeS001G009082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G009082F03LogY * q11EdgeS001G009082F03LogP6) / ((1 : Rat) - (q11EdgeS001G009082F03LogY ^ 2))))) + ((q11EdgeS001G009082F03LogUp - q11EdgeS001G009082F03LogDown) / q11EdgeS001G009082F03LogDown)) + ((q11EdgeS001G009082F03LogK : Rat) * L2.hi))) = N3.frac (3904411852083) 1099511627776 := root129_rup_cert (3904411852083 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G009082F03LogPositive.lo = N3.frac (3904411852081) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G009082F03LogPositive.hi = N3.frac (3904411852083) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3904411852081 : Int) * 1099511627776 = (3904411852081 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G009082F03LogY * q11EdgeS001G009082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G009082F03LogY * q11EdgeS001G009082F03LogP6) / ((1 : Rat) - (q11EdgeS001G009082F03LogY ^ 2))))) + ((q11EdgeS001G009082F03LogK : Rat) * L2.lo))) = q11EdgeS001G009082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3904411852083 : Int) * 1099511627776 = (3904411852083 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G009082F03LogY * q11EdgeS001G009082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G009082F03LogY * q11EdgeS001G009082F03LogP6) / ((1 : Rat) - (q11EdgeS001G009082F03LogY ^ 2))))) + ((q11EdgeS001G009082F03LogUp - q11EdgeS001G009082F03LogDown) / q11EdgeS001G009082F03LogDown)) + ((q11EdgeS001G009082F03LogK : Rat) * L2.hi))) = q11EdgeS001G009082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G009082F03LogValue : QI := ⟨((3904411852081 : Rat) / 1099511627776), ((3904411852083 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G009082F03LogValue_exact : logI q11EdgeS001G009082F03LogArgument = q11EdgeS001G009082F03LogValue := by
  refine q11LogI082_exact q11EdgeS001G009082F03LogArgument q11EdgeS001G009082F03LogK q11EdgeS001G009082F03LogPositive q11EdgeS001G009082F03LogValue q11EdgeS001G009082F03LogK_exact q11EdgeS001G009082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082F03LogArgument = N3.frac (873756077161726955972874375801300117591916441) (25072192307138922358311448679890686025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25072192307138922358311448679890686025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25072192307138922358311448679890686024999999 rfl
  have hInt7 : (0 : Int) * 25072192307138922358311448679890686025000000 < (873756077161726955972874375801300117591916441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 873756077161726955972874375801300117591916440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G009082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G009082F03LogPositive.lo = N3.frac (3904411852081) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G009082F03LogPositive.hi = N3.frac (3904411852083) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G009082F03LogValue.lo = N3.frac (3904411852081) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G009082F03LogValue.hi = N3.frac (3904411852083) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3904411852081 : Int) * 1099511627776 = (3904411852081 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G009082F03LogPositive.lo = q11EdgeS001G009082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3904411852083 : Int) * 1099511627776 = (3904411852083 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G009082F03LogPositive.hi = q11EdgeS001G009082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G009082F03AtanMagnitude : Rat := ((29556165545956513998021 : Rat) / 434919971650000000000)
def q11EdgeS001G009082F03AtanReduced : Rat := ((434919971650000000000 : Rat) / 29556165545956513998021)
def q11EdgeS001G009082F03AtanRatio : Rat := ((434919971650000000000 : Rat) / 29556165545956513998021)
def q11EdgeS001G009082F03AtanDown : Rat := ((16179350641 : Rat) / 1099511627776)
def q11EdgeS001G009082F03AtanUp : Rat := ((8089675321 : Rat) / 549755813888)
def q11EdgeS001G009082F03AtanIndex : Nat := 0
theorem q11EdgeS001G009082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G009082F03AtanArgument = q11EdgeS001G009082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G009082F03AtanArgument = N3.frac (29556165545956513998021) (434919971650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (434919971650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434919971649999999999 rfl
  have hInt5 : (0 : Int) * 434919971650000000000 ≤ (29556165545956513998021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29556165545956513998021 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G009082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G009082F03AtanMagnitude = N3.frac (29556165545956513998021) (434919971650000000000) := rfl
  have hInt8 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29556165545956513998021 : Int) * 434919971650000000000 = (29556165545956513998021 : Int) * 434919971650000000000 := rfl
  have hBridge11 : q11EdgeS001G009082F03AtanArgument = q11EdgeS001G009082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G009082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G009082F03AtanMagnitude = q11EdgeS001G009082F03AtanReduced := by
  have hBridge1 : q11EdgeS001G009082F03AtanMagnitude = N3.frac (29556165545956513998021) (434919971650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (434919971650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434919971649999999999 rfl
  have hInt5 : (1 : Int) * 434919971650000000000 < (29556165545956513998021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29121245574306513998020 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G009082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29556165545956513998021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29556165545956513998021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 434919971650000000000 * (29556165545956513998021 : Int) = (434919971650000000000 : Int) * 1 * (29556165545956513998021 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G009082F03AtanMagnitude) = N3.frac (434919971650000000000) (29556165545956513998021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G009082F03AtanReduced = N3.frac (434919971650000000000) (29556165545956513998021) := rfl
  have hInt14 : (29556165545956513998021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (29556165545956513998021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (434919971650000000000 : Int) * 29556165545956513998021 = (434919971650000000000 : Int) * 29556165545956513998021 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G009082F03AtanMagnitude) = q11EdgeS001G009082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G009082F03AtanIndex_exact : atIdx q11EdgeS001G009082F03AtanReduced = q11EdgeS001G009082F03AtanIndex := by
  have hBridge1 : q11EdgeS001G009082F03AtanReduced = N3.frac (434919971650000000000) (29556165545956513998021) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (29556165545956513998021 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29556165545956513998020 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (434919971650000000000 : Int) * 8 < (1 : Int) * 29556165545956513998021 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26076805772756513998020 rfl
  have hBridge13 : q11EdgeS001G009082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G009082F03AtanIndex]
theorem q11EdgeS001G009082F03AtanRatio_exact : (q11EdgeS001G009082F03AtanReduced - (q11EdgeS001G009082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G009082F03AtanReduced * ((q11EdgeS001G009082F03AtanIndex : Rat) / 4)) = q11EdgeS001G009082F03AtanRatio := by
  have hBridge1 : q11EdgeS001G009082F03AtanReduced = N3.frac (434919971650000000000) (29556165545956513998021) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G009082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G009082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G009082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G009082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (29556165545956513998021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29556165545956513998021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((434919971650000000000 : Int) * 1 - (0 : Int) * 29556165545956513998021) * (29556165545956513998021 : Int) = (434919971650000000000 : Int) * 29556165545956513998021 * 1 := rfl
  have hBridge16 : (q11EdgeS001G009082F03AtanReduced - ((q11EdgeS001G009082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (434919971650000000000) (29556165545956513998021) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (29556165545956513998021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (434919971650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 29556165545956513998021 * 1 := rfl
  have hBridge22 : (q11EdgeS001G009082F03AtanReduced * ((q11EdgeS001G009082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G009082F03AtanReduced * ((q11EdgeS001G009082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (29556165545956513998021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29556165545956513998021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (434919971650000000000 : Int) * 1 * (29556165545956513998021 : Int) = (434919971650000000000 : Int) * 29556165545956513998021 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G009082F03AtanReduced - ((q11EdgeS001G009082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G009082F03AtanReduced * ((q11EdgeS001G009082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (434919971650000000000) (29556165545956513998021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G009082F03AtanRatio = N3.frac (434919971650000000000) (29556165545956513998021) := rfl
  have hInt35 : (29556165545956513998021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29556165545956513998021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (434919971650000000000 : Int) * 29556165545956513998021 = (434919971650000000000 : Int) * 29556165545956513998021 := rfl
  have hBridge38 : ((q11EdgeS001G009082F03AtanReduced - ((q11EdgeS001G009082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G009082F03AtanReduced * ((q11EdgeS001G009082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G009082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G009082F03AtanDown_exact : rdn q11EdgeS001G009082F03AtanRatio = q11EdgeS001G009082F03AtanDown := by
  have hBridge1 : q11EdgeS001G009082F03AtanRatio = N3.frac (434919971650000000000) (29556165545956513998021) := rfl
  have hInt2 : 0 < (29556165545956513998021 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (16179350641 : Int) * 29556165545956513998021 ≤ (434919971650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9709632838393460918539 rfl
  have hInt4 : (434919971650000000000 : Int) * 1099511627776 < ((16179350641 : Int)+1) * 29556165545956513998021 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19846532707563053079481 rfl
  have hBridge5 : (rdn q11EdgeS001G009082F03AtanRatio) = N3.frac (16179350641) 1099511627776 := root129_rdn_cert (16179350641 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G009082F03AtanDown = N3.frac (16179350641) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (16179350641 : Int) * 1099511627776 = (16179350641 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G009082F03AtanRatio) = q11EdgeS001G009082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G009082F03AtanUp_exact : rup q11EdgeS001G009082F03AtanRatio = q11EdgeS001G009082F03AtanUp := by
  have hBridge1 : q11EdgeS001G009082F03AtanRatio = N3.frac (434919971650000000000) (29556165545956513998021) := rfl
  have hInt2 : 0 < (29556165545956513998021 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((16179350642 : Int)-1) * 29556165545956513998021 < (434919971650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9709632838393460918538 rfl
  have hInt4 : (434919971650000000000 : Int) * 1099511627776 ≤ (16179350642 : Int) * 29556165545956513998021 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19846532707563053079482 rfl
  have hBridge5 : (rup q11EdgeS001G009082F03AtanRatio) = N3.frac (16179350642) 1099511627776 := root129_rup_cert (16179350642 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G009082F03AtanUp = N3.frac (8089675321) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (16179350642 : Int) * 549755813888 = (8089675321 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G009082F03AtanRatio) = q11EdgeS001G009082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G009082F03AtanH0 : Rat := ((8946850104426771851813550371749007691403548832400178070357709747330064438468084458966592403587685227829734151344552138458533 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G009082F03AtanH1 : Rat := ((2466744556618831925596556440852282380694062639967202790901956934569487876801204327234468282371285947 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G009082F03AtanH2 : Rat := ((1224235671020538372554293995997398623206082187759104364129213063985413195493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G009082F03AtanH3 : Rat := ((144664298824251699758679321665925874118340885731455 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G009082F03AtanH4 : Rat := ((13295828073276441077770007 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G009082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G009082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G009082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G009082F03AtanP1 : Rat := ((261771387164427110881 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G009082F03AtanP2 : Rat := ((68524259137988394778480598686672668596161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G009082F03AtanP3 : Rat := ((17937690368965892446386819338333113706369197701520131357927841 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G009082F03AtanP4 : Rat := ((4695574090410186024630501435303047334105989557515285740377825365529153210503937921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G009082F03AtanP5 : Rat := ((1229166943180017476209368899468525522532781103320529619939819265263851295060635228723634561423407618401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G009082F03AtanP6 : Rat := ((321760735772891734689086559512735168482250050446681406619215586698928725346407961538078575196577962671686941846681362921281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G009082F03AtanH6_exact : hsum (-q11EdgeS001G009082F03AtanDown ^ 2) 6 0 = q11EdgeS001G009082F03AtanH6 := by
  have hBridge1 : q11EdgeS001G009082F03AtanDown = N3.frac (16179350641) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16179350641 : Int) * (16179350641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (261771387164427110881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082F03AtanDown * q11EdgeS001G009082F03AtanDown) = N3.frac (261771387164427110881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F03AtanDown ^ 2) = (q11EdgeS001G009082F03AtanDown * q11EdgeS001G009082F03AtanDown) := pow_two q11EdgeS001G009082F03AtanDown
  have hBridge8 : (q11EdgeS001G009082F03AtanDown ^ 2) = N3.frac (261771387164427110881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082F03AtanDown ^ 2)) = N3.frac (-261771387164427110881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (261771387164427110881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G009082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G009082F03AtanH5_exact : hsum (-q11EdgeS001G009082F03AtanDown ^ 2) 5 1 = q11EdgeS001G009082F03AtanH5 := by
  have hBridge1 : q11EdgeS001G009082F03AtanDown = N3.frac (16179350641) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16179350641 : Int) * (16179350641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (261771387164427110881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082F03AtanDown * q11EdgeS001G009082F03AtanDown) = N3.frac (261771387164427110881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F03AtanDown ^ 2) = (q11EdgeS001G009082F03AtanDown * q11EdgeS001G009082F03AtanDown) := pow_two q11EdgeS001G009082F03AtanDown
  have hBridge8 : (q11EdgeS001G009082F03AtanDown ^ 2) = N3.frac (261771387164427110881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082F03AtanDown ^ 2)) = N3.frac (-261771387164427110881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (261771387164427110881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-261771387164427110881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G009082F03AtanDown ^ 2)) * q11EdgeS001G009082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G009082F03AtanDown ^ 2)) * q11EdgeS001G009082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G009082F03AtanDown ^ 2)) * q11EdgeS001G009082F03AtanH6)) = q11EdgeS001G009082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082F03AtanDown ^ 2) 5 0 q11EdgeS001G009082F03AtanH6 q11EdgeS001G009082F03AtanH5 q11EdgeS001G009082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3f24a7cdd487f3dc : q11EdgeS001G009082F03AtanH4 = N3.frac (13295828073276441077770007) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G009082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F03AtanH4_exact : hsum (-q11EdgeS001G009082F03AtanDown ^ 2) 4 2 = q11EdgeS001G009082F03AtanH4 := by
  have hBridge1 : q11EdgeS001G009082F03AtanDown = N3.frac (16179350641) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16179350641 : Int) * (16179350641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (261771387164427110881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082F03AtanDown * q11EdgeS001G009082F03AtanDown) = N3.frac (261771387164427110881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F03AtanDown ^ 2) = (q11EdgeS001G009082F03AtanDown * q11EdgeS001G009082F03AtanDown) := pow_two q11EdgeS001G009082F03AtanDown
  have hBridge8 : (q11EdgeS001G009082F03AtanDown ^ 2) = N3.frac (261771387164427110881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082F03AtanDown ^ 2)) = N3.frac (-261771387164427110881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (261771387164427110881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082F03AtanH4 = N3.frac (13295828073276441077770007) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3f24a7cdd487f3dc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-261771387164427110881 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-261771387164427110881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G009082F03AtanDown ^ 2)) * q11EdgeS001G009082F03AtanH5) = N3.frac (-261771387164427110881) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-261771387164427110881 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13295828073276441077770007 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G009082F03AtanDown ^ 2)) * q11EdgeS001G009082F03AtanH5)) = N3.frac (13295828073276441077770007) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13295828073276441077770007 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13295828073276441077770007 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G009082F03AtanDown ^ 2)) * q11EdgeS001G009082F03AtanH5)) = q11EdgeS001G009082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082F03AtanDown ^ 2) 4 1 q11EdgeS001G009082F03AtanH5 q11EdgeS001G009082F03AtanH4 q11EdgeS001G009082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f3190df3caffbd23 : q11EdgeS001G009082F03AtanH3 = N3.frac (144664298824251699758679321665925874118340885731455) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G009082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F03AtanH3_exact : hsum (-q11EdgeS001G009082F03AtanDown ^ 2) 3 3 = q11EdgeS001G009082F03AtanH3 := by
  have hBridge1 : q11EdgeS001G009082F03AtanDown = N3.frac (16179350641) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16179350641 : Int) * (16179350641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (261771387164427110881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082F03AtanDown * q11EdgeS001G009082F03AtanDown) = N3.frac (261771387164427110881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F03AtanDown ^ 2) = (q11EdgeS001G009082F03AtanDown * q11EdgeS001G009082F03AtanDown) := pow_two q11EdgeS001G009082F03AtanDown
  have hBridge8 : (q11EdgeS001G009082F03AtanDown ^ 2) = N3.frac (261771387164427110881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082F03AtanDown ^ 2)) = N3.frac (-261771387164427110881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (261771387164427110881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082F03AtanH3 = N3.frac (144664298824251699758679321665925874118340885731455) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f3190df3caffbd23
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082F03AtanH4 = N3.frac (13295828073276441077770007) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3f24a7cdd487f3dc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-261771387164427110881 : Int) * (13295828073276441077770007 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-3480467358241306212210967569449261085205146167 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082F03AtanDown ^ 2)) * q11EdgeS001G009082F03AtanH4) = N3.frac (-3480467358241306212210967569449261085205146167) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-3480467358241306212210967569449261085205146167 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144664298824251699758679321665925874118340885731455 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G009082F03AtanDown ^ 2)) * q11EdgeS001G009082F03AtanH4)) = N3.frac (144664298824251699758679321665925874118340885731455) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144664298824251699758679321665925874118340885731455 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144664298824251699758679321665925874118340885731455 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G009082F03AtanDown ^ 2)) * q11EdgeS001G009082F03AtanH4)) = q11EdgeS001G009082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082F03AtanDown ^ 2) 3 2 q11EdgeS001G009082F03AtanH4 q11EdgeS001G009082F03AtanH3 q11EdgeS001G009082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d0a0ca0ac964ad1e : q11EdgeS001G009082F03AtanH2 = N3.frac (1224235671020538372554293995997398623206082187759104364129213063985413195493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G009082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F03AtanH2_exact : hsum (-q11EdgeS001G009082F03AtanDown ^ 2) 2 4 = q11EdgeS001G009082F03AtanH2 := by
  have hBridge1 : q11EdgeS001G009082F03AtanDown = N3.frac (16179350641) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16179350641 : Int) * (16179350641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (261771387164427110881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082F03AtanDown * q11EdgeS001G009082F03AtanDown) = N3.frac (261771387164427110881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F03AtanDown ^ 2) = (q11EdgeS001G009082F03AtanDown * q11EdgeS001G009082F03AtanDown) := pow_two q11EdgeS001G009082F03AtanDown
  have hBridge8 : (q11EdgeS001G009082F03AtanDown ^ 2) = N3.frac (261771387164427110881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082F03AtanDown ^ 2)) = N3.frac (-261771387164427110881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (261771387164427110881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082F03AtanH2 = N3.frac (1224235671020538372554293995997398623206082187759104364129213063985413195493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d0a0ca0ac964ad1e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082F03AtanH3 = N3.frac (144664298824251699758679321665925874118340885731455) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f3190df3caffbd23
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-261771387164427110881 : Int) * (144664298824251699758679321665925874118340885731455 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-37868974176393569386234403488781652472830555139914769812006702074461855 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082F03AtanDown ^ 2)) * q11EdgeS001G009082F03AtanH3) = N3.frac (-37868974176393569386234403488781652472830555139914769812006702074461855) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-37868974176393569386234403488781652472830555139914769812006702074461855 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224235671020538372554293995997398623206082187759104364129213063985413195493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G009082F03AtanDown ^ 2)) * q11EdgeS001G009082F03AtanH3)) = N3.frac (1224235671020538372554293995997398623206082187759104364129213063985413195493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224235671020538372554293995997398623206082187759104364129213063985413195493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224235671020538372554293995997398623206082187759104364129213063985413195493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G009082F03AtanDown ^ 2)) * q11EdgeS001G009082F03AtanH3)) = q11EdgeS001G009082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082F03AtanDown ^ 2) 2 3 q11EdgeS001G009082F03AtanH3 q11EdgeS001G009082F03AtanH2 q11EdgeS001G009082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_72acc237d108fbf2 : q11EdgeS001G009082F03AtanH1 = N3.frac (2466744556618831925596556440852282380694062639967202790901956934569487876801204327234468282371285947) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G009082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F03AtanH1_exact : hsum (-q11EdgeS001G009082F03AtanDown ^ 2) 1 5 = q11EdgeS001G009082F03AtanH1 := by
  have hBridge1 : q11EdgeS001G009082F03AtanDown = N3.frac (16179350641) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16179350641 : Int) * (16179350641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (261771387164427110881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082F03AtanDown * q11EdgeS001G009082F03AtanDown) = N3.frac (261771387164427110881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F03AtanDown ^ 2) = (q11EdgeS001G009082F03AtanDown * q11EdgeS001G009082F03AtanDown) := pow_two q11EdgeS001G009082F03AtanDown
  have hBridge8 : (q11EdgeS001G009082F03AtanDown ^ 2) = N3.frac (261771387164427110881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082F03AtanDown ^ 2)) = N3.frac (-261771387164427110881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (261771387164427110881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082F03AtanH1 = N3.frac (2466744556618831925596556440852282380694062639967202790901956934569487876801204327234468282371285947) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_72acc237d108fbf2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082F03AtanH2 = N3.frac (1224235671020538372554293995997398623206082187759104364129213063985413195493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d0a0ca0ac964ad1e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-261771387164427110881 : Int) * (1224235671020538372554293995997398623206082187759104364129213063985413195493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-320469869819219569693629773550311672061083354731158386876122465175906475435508042052928040459333 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082F03AtanDown ^ 2)) * q11EdgeS001G009082F03AtanH2) = N3.frac (-320469869819219569693629773550311672061083354731158386876122465175906475435508042052928040459333) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-320469869819219569693629773550311672061083354731158386876122465175906475435508042052928040459333 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466744556618831925596556440852282380694062639967202790901956934569487876801204327234468282371285947 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G009082F03AtanDown ^ 2)) * q11EdgeS001G009082F03AtanH2)) = N3.frac (2466744556618831925596556440852282380694062639967202790901956934569487876801204327234468282371285947) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466744556618831925596556440852282380694062639967202790901956934569487876801204327234468282371285947 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466744556618831925596556440852282380694062639967202790901956934569487876801204327234468282371285947 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G009082F03AtanDown ^ 2)) * q11EdgeS001G009082F03AtanH2)) = q11EdgeS001G009082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082F03AtanDown ^ 2) 1 4 q11EdgeS001G009082F03AtanH2 q11EdgeS001G009082F03AtanH1 q11EdgeS001G009082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bfa5b6fc192e7dec : q11EdgeS001G009082F03AtanH0 = N3.frac (8946850104426771851813550371749007691403548832400178070357709747330064438468084458966592403587685227829734151344552138458533) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G009082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F03AtanH0_exact : hsum (-q11EdgeS001G009082F03AtanDown ^ 2) 0 6 = q11EdgeS001G009082F03AtanH0 := by
  have hBridge1 : q11EdgeS001G009082F03AtanDown = N3.frac (16179350641) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16179350641 : Int) * (16179350641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (261771387164427110881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082F03AtanDown * q11EdgeS001G009082F03AtanDown) = N3.frac (261771387164427110881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082F03AtanDown ^ 2) = (q11EdgeS001G009082F03AtanDown * q11EdgeS001G009082F03AtanDown) := pow_two q11EdgeS001G009082F03AtanDown
  have hBridge8 : (q11EdgeS001G009082F03AtanDown ^ 2) = N3.frac (261771387164427110881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082F03AtanDown ^ 2)) = N3.frac (-261771387164427110881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (261771387164427110881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082F03AtanH0 = N3.frac (8946850104426771851813550371749007691403548832400178070357709747330064438468084458966592403587685227829734151344552138458533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bfa5b6fc192e7dec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082F03AtanH1 = N3.frac (2466744556618831925596556440852282380694062639967202790901956934569487876801204327234468282371285947) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_72acc237d108fbf2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-261771387164427110881 : Int) * (2466744556618831925596556440852282380694062639967202790901956934569487876801204327234468282371285947 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-645723144366411344209559241428453148881739753081401600524923083279571820270280425128745527992358095670339541017926089307 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082F03AtanDown ^ 2)) * q11EdgeS001G009082F03AtanH1) = N3.frac (-645723144366411344209559241428453148881739753081401600524923083279571820270280425128745527992358095670339541017926089307) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-645723144366411344209559241428453148881739753081401600524923083279571820270280425128745527992358095670339541017926089307 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946850104426771851813550371749007691403548832400178070357709747330064438468084458966592403587685227829734151344552138458533 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G009082F03AtanDown ^ 2)) * q11EdgeS001G009082F03AtanH1)) = N3.frac (8946850104426771851813550371749007691403548832400178070357709747330064438468084458966592403587685227829734151344552138458533) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946850104426771851813550371749007691403548832400178070357709747330064438468084458966592403587685227829734151344552138458533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946850104426771851813550371749007691403548832400178070357709747330064438468084458966592403587685227829734151344552138458533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G009082F03AtanDown ^ 2)) * q11EdgeS001G009082F03AtanH1)) = q11EdgeS001G009082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082F03AtanDown ^ 2) 0 5 q11EdgeS001G009082F03AtanH1 q11EdgeS001G009082F03AtanH0 q11EdgeS001G009082F03AtanH1_exact hBridge33
theorem q11EdgeS001G009082F03AtanP0_exact : (q11EdgeS001G009082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G009082F03AtanP0 := by
  have hBridge1 : q11EdgeS001G009082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G009082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2d0232bb4045af86 : q11EdgeS001G009082F03AtanP1 = N3.frac (261771387164427110881) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G009082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F03AtanP1_exact : (q11EdgeS001G009082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G009082F03AtanP1 := by
  have hBridge1 : q11EdgeS001G009082F03AtanP1 = N3.frac (261771387164427110881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2d0232bb4045af86
  have hBridge2 : q11EdgeS001G009082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G009082F03AtanDown = N3.frac (16179350641) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16179350641 : Int) * (16179350641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (261771387164427110881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G009082F03AtanDown * q11EdgeS001G009082F03AtanDown) = N3.frac (261771387164427110881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082F03AtanDown ^ 2) = (q11EdgeS001G009082F03AtanDown * q11EdgeS001G009082F03AtanDown) := pow_two q11EdgeS001G009082F03AtanDown
  have hBridge10 : (q11EdgeS001G009082F03AtanDown ^ 2) = N3.frac (261771387164427110881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (261771387164427110881 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (261771387164427110881 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082F03AtanP0 * (q11EdgeS001G009082F03AtanDown ^ 2)) = N3.frac (261771387164427110881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (261771387164427110881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (261771387164427110881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082F03AtanP0 * (q11EdgeS001G009082F03AtanDown ^ 2)) = q11EdgeS001G009082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082F03AtanDown ^ 2) 0 q11EdgeS001G009082F03AtanP0 q11EdgeS001G009082F03AtanP1 q11EdgeS001G009082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_df3c4a4f76fde400 : q11EdgeS001G009082F03AtanP2 = N3.frac (68524259137988394778480598686672668596161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G009082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F03AtanP2_exact : (q11EdgeS001G009082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G009082F03AtanP2 := by
  have hBridge1 : q11EdgeS001G009082F03AtanP2 = N3.frac (68524259137988394778480598686672668596161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_df3c4a4f76fde400
  have hBridge2 : q11EdgeS001G009082F03AtanP1 = N3.frac (261771387164427110881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2d0232bb4045af86
  have hBridge3 : q11EdgeS001G009082F03AtanDown = N3.frac (16179350641) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16179350641 : Int) * (16179350641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (261771387164427110881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G009082F03AtanDown * q11EdgeS001G009082F03AtanDown) = N3.frac (261771387164427110881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082F03AtanDown ^ 2) = (q11EdgeS001G009082F03AtanDown * q11EdgeS001G009082F03AtanDown) := pow_two q11EdgeS001G009082F03AtanDown
  have hBridge10 : (q11EdgeS001G009082F03AtanDown ^ 2) = N3.frac (261771387164427110881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (261771387164427110881 : Int) * (261771387164427110881 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (68524259137988394778480598686672668596161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082F03AtanP1 * (q11EdgeS001G009082F03AtanDown ^ 2)) = N3.frac (68524259137988394778480598686672668596161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (68524259137988394778480598686672668596161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (68524259137988394778480598686672668596161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082F03AtanP1 * (q11EdgeS001G009082F03AtanDown ^ 2)) = q11EdgeS001G009082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082F03AtanDown ^ 2) 1 q11EdgeS001G009082F03AtanP1 q11EdgeS001G009082F03AtanP2 q11EdgeS001G009082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6f320dbdd7491741 : q11EdgeS001G009082F03AtanP3 = N3.frac (17937690368965892446386819338333113706369197701520131357927841) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G009082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F03AtanP3_exact : (q11EdgeS001G009082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G009082F03AtanP3 := by
  have hBridge1 : q11EdgeS001G009082F03AtanP3 = N3.frac (17937690368965892446386819338333113706369197701520131357927841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6f320dbdd7491741
  have hBridge2 : q11EdgeS001G009082F03AtanP2 = N3.frac (68524259137988394778480598686672668596161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_df3c4a4f76fde400
  have hBridge3 : q11EdgeS001G009082F03AtanDown = N3.frac (16179350641) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16179350641 : Int) * (16179350641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (261771387164427110881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G009082F03AtanDown * q11EdgeS001G009082F03AtanDown) = N3.frac (261771387164427110881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082F03AtanDown ^ 2) = (q11EdgeS001G009082F03AtanDown * q11EdgeS001G009082F03AtanDown) := pow_two q11EdgeS001G009082F03AtanDown
  have hBridge10 : (q11EdgeS001G009082F03AtanDown ^ 2) = N3.frac (261771387164427110881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (68524259137988394778480598686672668596161 : Int) * (261771387164427110881 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (17937690368965892446386819338333113706369197701520131357927841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082F03AtanP2 * (q11EdgeS001G009082F03AtanDown ^ 2)) = N3.frac (17937690368965892446386819338333113706369197701520131357927841) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17937690368965892446386819338333113706369197701520131357927841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (17937690368965892446386819338333113706369197701520131357927841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082F03AtanP2 * (q11EdgeS001G009082F03AtanDown ^ 2)) = q11EdgeS001G009082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082F03AtanDown ^ 2) 2 q11EdgeS001G009082F03AtanP2 q11EdgeS001G009082F03AtanP3 q11EdgeS001G009082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d072760a16590352 : q11EdgeS001G009082F03AtanP4 = N3.frac (4695574090410186024630501435303047334105989557515285740377825365529153210503937921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G009082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F03AtanP4_exact : (q11EdgeS001G009082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G009082F03AtanP4 := by
  have hBridge1 : q11EdgeS001G009082F03AtanP4 = N3.frac (4695574090410186024630501435303047334105989557515285740377825365529153210503937921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d072760a16590352
  have hBridge2 : q11EdgeS001G009082F03AtanP3 = N3.frac (17937690368965892446386819338333113706369197701520131357927841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6f320dbdd7491741
  have hBridge3 : q11EdgeS001G009082F03AtanDown = N3.frac (16179350641) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16179350641 : Int) * (16179350641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (261771387164427110881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G009082F03AtanDown * q11EdgeS001G009082F03AtanDown) = N3.frac (261771387164427110881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082F03AtanDown ^ 2) = (q11EdgeS001G009082F03AtanDown * q11EdgeS001G009082F03AtanDown) := pow_two q11EdgeS001G009082F03AtanDown
  have hBridge10 : (q11EdgeS001G009082F03AtanDown ^ 2) = N3.frac (261771387164427110881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17937690368965892446386819338333113706369197701520131357927841 : Int) * (261771387164427110881 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (4695574090410186024630501435303047334105989557515285740377825365529153210503937921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082F03AtanP3 * (q11EdgeS001G009082F03AtanDown ^ 2)) = N3.frac (4695574090410186024630501435303047334105989557515285740377825365529153210503937921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4695574090410186024630501435303047334105989557515285740377825365529153210503937921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (4695574090410186024630501435303047334105989557515285740377825365529153210503937921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082F03AtanP3 * (q11EdgeS001G009082F03AtanDown ^ 2)) = q11EdgeS001G009082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082F03AtanDown ^ 2) 3 q11EdgeS001G009082F03AtanP3 q11EdgeS001G009082F03AtanP4 q11EdgeS001G009082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ec5c2219f7e3afa1 : q11EdgeS001G009082F03AtanP5 = N3.frac (1229166943180017476209368899468525522532781103320529619939819265263851295060635228723634561423407618401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G009082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F03AtanP5_exact : (q11EdgeS001G009082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G009082F03AtanP5 := by
  have hBridge1 : q11EdgeS001G009082F03AtanP5 = N3.frac (1229166943180017476209368899468525522532781103320529619939819265263851295060635228723634561423407618401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ec5c2219f7e3afa1
  have hBridge2 : q11EdgeS001G009082F03AtanP4 = N3.frac (4695574090410186024630501435303047334105989557515285740377825365529153210503937921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d072760a16590352
  have hBridge3 : q11EdgeS001G009082F03AtanDown = N3.frac (16179350641) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16179350641 : Int) * (16179350641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (261771387164427110881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G009082F03AtanDown * q11EdgeS001G009082F03AtanDown) = N3.frac (261771387164427110881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082F03AtanDown ^ 2) = (q11EdgeS001G009082F03AtanDown * q11EdgeS001G009082F03AtanDown) := pow_two q11EdgeS001G009082F03AtanDown
  have hBridge10 : (q11EdgeS001G009082F03AtanDown ^ 2) = N3.frac (261771387164427110881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4695574090410186024630501435303047334105989557515285740377825365529153210503937921 : Int) * (261771387164427110881 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1229166943180017476209368899468525522532781103320529619939819265263851295060635228723634561423407618401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082F03AtanP4 * (q11EdgeS001G009082F03AtanDown ^ 2)) = N3.frac (1229166943180017476209368899468525522532781103320529619939819265263851295060635228723634561423407618401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1229166943180017476209368899468525522532781103320529619939819265263851295060635228723634561423407618401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1229166943180017476209368899468525522532781103320529619939819265263851295060635228723634561423407618401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082F03AtanP4 * (q11EdgeS001G009082F03AtanDown ^ 2)) = q11EdgeS001G009082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082F03AtanDown ^ 2) 4 q11EdgeS001G009082F03AtanP4 q11EdgeS001G009082F03AtanP5 q11EdgeS001G009082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6a7aabe2e637d5fc : q11EdgeS001G009082F03AtanP6 = N3.frac (321760735772891734689086559512735168482250050446681406619215586698928725346407961538078575196577962671686941846681362921281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G009082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F03AtanP6_exact : (q11EdgeS001G009082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G009082F03AtanP6 := by
  have hBridge1 : q11EdgeS001G009082F03AtanP6 = N3.frac (321760735772891734689086559512735168482250050446681406619215586698928725346407961538078575196577962671686941846681362921281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6a7aabe2e637d5fc
  have hBridge2 : q11EdgeS001G009082F03AtanP5 = N3.frac (1229166943180017476209368899468525522532781103320529619939819265263851295060635228723634561423407618401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ec5c2219f7e3afa1
  have hBridge3 : q11EdgeS001G009082F03AtanDown = N3.frac (16179350641) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16179350641 : Int) * (16179350641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (261771387164427110881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G009082F03AtanDown * q11EdgeS001G009082F03AtanDown) = N3.frac (261771387164427110881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082F03AtanDown ^ 2) = (q11EdgeS001G009082F03AtanDown * q11EdgeS001G009082F03AtanDown) := pow_two q11EdgeS001G009082F03AtanDown
  have hBridge10 : (q11EdgeS001G009082F03AtanDown ^ 2) = N3.frac (261771387164427110881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1229166943180017476209368899468525522532781103320529619939819265263851295060635228723634561423407618401 : Int) * (261771387164427110881 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (321760735772891734689086559512735168482250050446681406619215586698928725346407961538078575196577962671686941846681362921281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082F03AtanP5 * (q11EdgeS001G009082F03AtanDown ^ 2)) = N3.frac (321760735772891734689086559512735168482250050446681406619215586698928725346407961538078575196577962671686941846681362921281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (321760735772891734689086559512735168482250050446681406619215586698928725346407961538078575196577962671686941846681362921281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (321760735772891734689086559512735168482250050446681406619215586698928725346407961538078575196577962671686941846681362921281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082F03AtanP5 * (q11EdgeS001G009082F03AtanDown ^ 2)) = q11EdgeS001G009082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082F03AtanDown ^ 2) 5 q11EdgeS001G009082F03AtanP5 q11EdgeS001G009082F03AtanP6 q11EdgeS001G009082F03AtanP5_exact hBridge19
def q11EdgeS001G009082F03AtanSeries : QI := ⟨((2274962560870236462721900503607865885537293639369591402556112974899054070671282483225840197367821770455154522206116707669302179134399282729843915905020073065799 : Rat) / (45045 * 2 ^ 520)), ((2274962561010855626170920450417232302822227009350754138907279816879485956321874229395281371035717834627544459248555811565770155783836907540779475763604559512249 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G009082F03AtanShifted : QI := ⟨((2274962560870236462721900503607865885537293639369591402556112974899054070671282483225840197367821770455154522206116707669302179134399282729843915905020073065799 : Rat) / (45045 * 2 ^ 520)), ((2274962561010855626170920450417232302822227009350754138907279816879485956321874229395281371035717834627544459248555811565770155783836907540779475763604559512249 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G009082F03AtanPositive : QI := ⟨((4588883128387662595029114438417599644106104706071168595976450206620238801848257121495474520323140200807521666254552693398995112276367254432586917348840272468371189726458499307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4588883128390344692735376683086766680235356809375415806098194765426044387062223982504442361574671126679218933492720020420953439713119779055249289169904316982031496518926249749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G009082F03AtanValue : QI := ⟨((53466582599 : Rat) / 34359738368), ((855465321585 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_1ef27b93c6d7c0ff : q11EdgeS001G009082F03AtanSeries.lo = N3.frac (2274962560870236462721900503607865885537293639369591402556112974899054070671282483225840197367821770455154522206116707669302179134399282729843915905020073065799) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G009082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7c2fb9e6e0f5bc2d : q11EdgeS001G009082F03AtanSeries.hi = N3.frac (2274962561010855626170920450417232302822227009350754138907279816879485956321874229395281371035717834627544459248555811565770155783836907540779475763604559512249) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G009082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F03AtanSeries_exact : atser q11EdgeS001G009082F03AtanRatio = q11EdgeS001G009082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G009082F03AtanRatio q11EdgeS001G009082F03AtanDown q11EdgeS001G009082F03AtanUp q11EdgeS001G009082F03AtanH0 q11EdgeS001G009082F03AtanP6 q11EdgeS001G009082F03AtanSeries
    q11EdgeS001G009082F03AtanDown_exact q11EdgeS001G009082F03AtanUp_exact q11EdgeS001G009082F03AtanH0_exact q11EdgeS001G009082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082F03AtanDown = N3.frac (16179350641) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G009082F03AtanUp = N3.frac (8089675321) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G009082F03AtanH0 = N3.frac (8946850104426771851813550371749007691403548832400178070357709747330064438468084458966592403587685227829734151344552138458533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bfa5b6fc192e7dec
  have hBridge7 : q11EdgeS001G009082F03AtanP6 = N3.frac (321760735772891734689086559512735168482250050446681406619215586698928725346407961538078575196577962671686941846681362921281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6a7aabe2e637d5fc
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (16179350641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16179350641 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G009082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (16179350641 : Int) * (8946850104426771851813550371749007691403548832400178070357709747330064438468084458966592403587685227829734151344552138458533 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (144754224971988208098200323219643095883023937991168622631156154299756626111099907349223275002572145690593240280416070653226986645469653 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G009082F03AtanDown * q11EdgeS001G009082F03AtanH0) = N3.frac (144754224971988208098200323219643095883023937991168622631156154299756626111099907349223275002572145690593240280416070653226986645469653) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (16179350641 : Int) * (321760735772891734689086559512735168482250050446681406619215586698928725346407961538078575196577962671686941846681362921281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5205879766575767518065474562356856395846535350816797152507387345574503546446718599558614941515120361358632195118433832903181379891121 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G009082F03AtanDown * q11EdgeS001G009082F03AtanP6) = N3.frac (5205879766575767518065474562356856395846535350816797152507387345574503546446718599558614941515120361358632195118433832903181379891121) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5205879766575767518065474562356856395846535350816797152507387345574503546446718599558614941515120361358632195118433832903181379891121 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (5205879766575767518065474562356856395846535350816797152507387345574503546446718599558614941515120361358632195118433832903181379891121 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G009082F03AtanDown * q11EdgeS001G009082F03AtanP6) / (13 : Rat)) = N3.frac (5205879766575767518065474562356856395846535350816797152507387345574503546446718599558614941515120361358632195118433832903181379891121) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((144754224971988208098200323219643095883023937991168622631156154299756626111099907349223275002572145690593240280416070653226986645469653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (5205879766575767518065474562356856395846535350816797152507387345574503546446718599558614941515120361358632195118433832903181379891121 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2274962560870236462721900503607865885537293639369591402556112974899054070671282483225840197367821770455154522206116707669302179134399282729843915905020073065799 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G009082F03AtanDown * q11EdgeS001G009082F03AtanH0) - ((q11EdgeS001G009082F03AtanDown * q11EdgeS001G009082F03AtanP6) / (13 : Rat))) = N3.frac (2274962560870236462721900503607865885537293639369591402556112974899054070671282483225840197367821770455154522206116707669302179134399282729843915905020073065799) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((144754224971988208098200323219643095883023937991168622631156154299756626111099907349223275002572145690593240280416070653226986645469653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (5205879766575767518065474562356856395846535350816797152507387345574503546446718599558614941515120361358632195118433832903181379891121 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2274962560870236462721936580354648255606193833108308535570936191389035231075549359420145028677398646215049463407661407453406394455511453476305934951982718534329 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G009082F03AtanDown * q11EdgeS001G009082F03AtanH0) + ((q11EdgeS001G009082F03AtanDown * q11EdgeS001G009082F03AtanP6) / (13 : Rat))) = N3.frac (2274962560870236462721936580354648255606193833108308535570936191389035231075549359420145028677398646215049463407661407453406394455511453476305934951982718534329) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((8089675321 : Int) * 1099511627776 - (16179350641 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G009082F03AtanUp - q11EdgeS001G009082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2274962560870236462721936580354648255606193833108308535570936191389035231075549359420145028677398646215049463407661407453406394455511453476305934951982718534329 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2274962561010855626170920450417232302822227009350754138907279816879485956321874229395281371035717834627544459248555811565770155783836907540779475763604559512249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G009082F03AtanDown * q11EdgeS001G009082F03AtanH0) + ((q11EdgeS001G009082F03AtanDown * q11EdgeS001G009082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G009082F03AtanUp - q11EdgeS001G009082F03AtanDown)) = N3.frac (2274962561010855626170920450417232302822227009350754138907279816879485956321874229395281371035717834627544459248555811565770155783836907540779475763604559512249) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G009082F03AtanSeries.lo = N3.frac (2274962560870236462721900503607865885537293639369591402556112974899054070671282483225840197367821770455154522206116707669302179134399282729843915905020073065799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ef27b93c6d7c0ff
  have hBridge52 : q11EdgeS001G009082F03AtanSeries.hi = N3.frac (2274962561010855626170920450417232302822227009350754138907279816879485956321874229395281371035717834627544459248555811565770155783836907540779475763604559512249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c2fb9e6e0f5bc2d
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2274962560870236462721900503607865885537293639369591402556112974899054070671282483225840197367821770455154522206116707669302179134399282729843915905020073065799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2274962560870236462721900503607865885537293639369591402556112974899054070671282483225840197367821770455154522206116707669302179134399282729843915905020073065799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G009082F03AtanDown * q11EdgeS001G009082F03AtanH0) - ((q11EdgeS001G009082F03AtanDown * q11EdgeS001G009082F03AtanP6) / (13 : Rat))) = q11EdgeS001G009082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2274962561010855626170920450417232302822227009350754138907279816879485956321874229395281371035717834627544459248555811565770155783836907540779475763604559512249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2274962561010855626170920450417232302822227009350754138907279816879485956321874229395281371035717834627544459248555811565770155783836907540779475763604559512249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G009082F03AtanDown * q11EdgeS001G009082F03AtanH0) + ((q11EdgeS001G009082F03AtanDown * q11EdgeS001G009082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G009082F03AtanUp - q11EdgeS001G009082F03AtanDown)) = q11EdgeS001G009082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_23186f3848f9f133 : q11EdgeS001G009082F03AtanShifted.lo = N3.frac (2274962560870236462721900503607865885537293639369591402556112974899054070671282483225840197367821770455154522206116707669302179134399282729843915905020073065799) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G009082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2ca5eaf41729d002 : q11EdgeS001G009082F03AtanShifted.hi = N3.frac (2274962561010855626170920450417232302822227009350754138907279816879485956321874229395281371035717834627544459248555811565770155783836907540779475763604559512249) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G009082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F03AtanShifted_exact : atanS q11EdgeS001G009082F03AtanReduced = q11EdgeS001G009082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G009082F03AtanReduced q11EdgeS001G009082F03AtanRatio q11EdgeS001G009082F03AtanIndex q11EdgeS001G009082F03AtanSeries q11EdgeS001G009082F03AtanShifted
    q11EdgeS001G009082F03AtanIndex_exact q11EdgeS001G009082F03AtanRatio_exact q11EdgeS001G009082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082F03AtanSeries.lo = N3.frac (2274962560870236462721900503607865885537293639369591402556112974899054070671282483225840197367821770455154522206116707669302179134399282729843915905020073065799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ef27b93c6d7c0ff
  have hBridge5 : q11EdgeS001G009082F03AtanSeries.hi = N3.frac (2274962561010855626170920450417232302822227009350754138907279816879485956321874229395281371035717834627544459248555811565770155783836907540779475763604559512249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c2fb9e6e0f5bc2d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2274962560870236462721900503607865885537293639369591402556112974899054070671282483225840197367821770455154522206116707669302179134399282729843915905020073065799 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2274962560870236462721900503607865885537293639369591402556112974899054070671282483225840197367821770455154522206116707669302179134399282729843915905020073065799 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G009082F03AtanSeries.lo) = N3.frac (2274962560870236462721900503607865885537293639369591402556112974899054070671282483225840197367821770455154522206116707669302179134399282729843915905020073065799) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2274962561010855626170920450417232302822227009350754138907279816879485956321874229395281371035717834627544459248555811565770155783836907540779475763604559512249 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2274962561010855626170920450417232302822227009350754138907279816879485956321874229395281371035717834627544459248555811565770155783836907540779475763604559512249 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G009082F03AtanSeries.hi) = N3.frac (2274962561010855626170920450417232302822227009350754138907279816879485956321874229395281371035717834627544459248555811565770155783836907540779475763604559512249) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G009082F03AtanShifted.lo = N3.frac (2274962560870236462721900503607865885537293639369591402556112974899054070671282483225840197367821770455154522206116707669302179134399282729843915905020073065799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_23186f3848f9f133
  have hBridge17 : q11EdgeS001G009082F03AtanShifted.hi = N3.frac (2274962561010855626170920450417232302822227009350754138907279816879485956321874229395281371035717834627544459248555811565770155783836907540779475763604559512249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2ca5eaf41729d002
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2274962560870236462721900503607865885537293639369591402556112974899054070671282483225840197367821770455154522206116707669302179134399282729843915905020073065799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2274962560870236462721900503607865885537293639369591402556112974899054070671282483225840197367821770455154522206116707669302179134399282729843915905020073065799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G009082F03AtanSeries.lo) = q11EdgeS001G009082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2274962561010855626170920450417232302822227009350754138907279816879485956321874229395281371035717834627544459248555811565770155783836907540779475763604559512249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2274962561010855626170920450417232302822227009350754138907279816879485956321874229395281371035717834627544459248555811565770155783836907540779475763604559512249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G009082F03AtanSeries.hi) = q11EdgeS001G009082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G009082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_65fd3bb0f7a5f4c7 : q11EdgeS001G009082F03AtanPositive.lo = N3.frac (4588883128387662595029114438417599644106104706071168595976450206620238801848257121495474520323140200807521666254552693398995112276367254432586917348840272468371189726458499307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G009082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f633554c76ff36ca : q11EdgeS001G009082F03AtanPositive.hi = N3.frac (4588883128390344692735376683086766680235356809375415806098194765426044387062223982504442361574671126679218933492720020420953439713119779055249289169904316982031496518926249749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G009082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082F03AtanPositive_exact : atanP q11EdgeS001G009082F03AtanMagnitude = q11EdgeS001G009082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G009082F03AtanMagnitude q11EdgeS001G009082F03AtanReduced q11EdgeS001G009082F03AtanShifted q11EdgeS001G009082F03AtanPositive
    q11EdgeS001G009082F03AtanReduced_exact q11EdgeS001G009082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082F03AtanMagnitude = N3.frac (29556165545956513998021) (434919971650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (434919971650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434919971649999999999 rfl
  have hInt7 : (1 : Int) * 434919971650000000000 < (29556165545956513998021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29121245574306513998020 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G009082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G009082F03AtanShifted.lo = N3.frac (2274962560870236462721900503607865885537293639369591402556112974899054070671282483225840197367821770455154522206116707669302179134399282729843915905020073065799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_23186f3848f9f133
  have hBridge24 : q11EdgeS001G009082F03AtanShifted.hi = N3.frac (2274962561010855626170920450417232302822227009350754138907279816879485956321874229395281371035717834627544459248555811565770155783836907540779475763604559512249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2ca5eaf41729d002
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2274962561010855626170920450417232302822227009350754138907279816879485956321874229395281371035717834627544459248555811565770155783836907540779475763604559512249 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4588883128387662595029114438417599644106104706071168595976450206620238801848257121495474520323140200807521666254552693398995112276367254432586917348840272468371189726458499307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G009082F03AtanShifted.hi) = N3.frac (4588883128387662595029114438417599644106104706071168595976450206620238801848257121495474520323140200807521666254552693398995112276367254432586917348840272468371189726458499307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2274962560870236462721900503607865885537293639369591402556112974899054070671282483225840197367821770455154522206116707669302179134399282729843915905020073065799 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4588883128390344692735376683086766680235356809375415806098194765426044387062223982504442361574671126679218933492720020420953439713119779055249289169904316982031496518926249749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G009082F03AtanShifted.lo) = N3.frac (4588883128390344692735376683086766680235356809375415806098194765426044387062223982504442361574671126679218933492720020420953439713119779055249289169904316982031496518926249749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G009082F03AtanPositive.lo = N3.frac (4588883128387662595029114438417599644106104706071168595976450206620238801848257121495474520323140200807521666254552693398995112276367254432586917348840272468371189726458499307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_65fd3bb0f7a5f4c7
  have hBridge46 : q11EdgeS001G009082F03AtanPositive.hi = N3.frac (4588883128390344692735376683086766680235356809375415806098194765426044387062223982504442361574671126679218933492720020420953439713119779055249289169904316982031496518926249749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f633554c76ff36ca
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4588883128387662595029114438417599644106104706071168595976450206620238801848257121495474520323140200807521666254552693398995112276367254432586917348840272468371189726458499307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4588883128387662595029114438417599644106104706071168595976450206620238801848257121495474520323140200807521666254552693398995112276367254432586917348840272468371189726458499307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G009082F03AtanShifted.hi) = q11EdgeS001G009082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4588883128390344692735376683086766680235356809375415806098194765426044387062223982504442361574671126679218933492720020420953439713119779055249289169904316982031496518926249749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4588883128390344692735376683086766680235356809375415806098194765426044387062223982504442361574671126679218933492720020420953439713119779055249289169904316982031496518926249749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G009082F03AtanShifted.lo) = q11EdgeS001G009082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G009082F03AtanValue_exact : atanI q11EdgeS001G009082F03AtanArgument = q11EdgeS001G009082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G009082F03AtanArgument q11EdgeS001G009082F03AtanMagnitude q11EdgeS001G009082F03AtanPositive q11EdgeS001G009082F03AtanValue
    q11EdgeS001G009082F03AtanMagnitude_exact q11EdgeS001G009082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082F03AtanArgument = N3.frac (29556165545956513998021) (434919971650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (434919971650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434919971649999999999 rfl
  have hInt7 : (0 : Int) * 434919971650000000000 ≤ (29556165545956513998021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29556165545956513998021 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G009082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G009082F03AtanPositive.lo = N3.frac (4588883128387662595029114438417599644106104706071168595976450206620238801848257121495474520323140200807521666254552693398995112276367254432586917348840272468371189726458499307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_65fd3bb0f7a5f4c7
  have hBridge10 : q11EdgeS001G009082F03AtanPositive.hi = N3.frac (4588883128390344692735376683086766680235356809375415806098194765426044387062223982504442361574671126679218933492720020420953439713119779055249289169904316982031496518926249749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f633554c76ff36ca
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1710930643168 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4588883128387662595029114438417599644106104706071168595976450206620238801848257121495474520323140200807521666254552693398995112276367254432586917348840272468371189726458499307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1992183251526394912954670661957872174442810858984362317069912994121694772762374781628932967984143770856884879852197454751435882207848352972657191061908240320112748749737951232 rfl
  have hInt13 : (4588883128387662595029114438417599644106104706071168595976450206620238801848257121495474520323140200807521666254552693398995112276367254432586917348840272468371189726458499307 : Int) * 1099511627776 < ((1710930643168 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 956814347127239297740211935914111901789161960295834751775584199396112164418596524865405058192263284320348933878321413220767944214339797629086479443360598079887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G009082F03AtanPositive.lo) = N3.frac (1710930643168) 1099511627776 := root129_rdn_cert (1710930643168 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1710930643170 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4588883128390344692735376683086766680235356809375415806098194765426044387062223982504442361574671126679218933492720020420953439713119779055249289169904316982031496518926249749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1992183267739437247187214556601270531735396214970228233666669478204868433672780343242124299001990744607884675093989682001402090926684822213994508117405591225878453218101428223 rfl
  have hInt17 : (4588883128390344692735376683086766680235356809375415806098194765426044387062223982504442361574671126679218933492720020420953439713119779055249289169904316982031496518926249749 : Int) * 1099511627776 ≤ (1710930643170 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 956814330914196963507668041270713544496576604309968835178827715312938503508190963252213727174416310569349138636529185970801735495503328387749162387863247174121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G009082F03AtanPositive.hi) = N3.frac (1710930643170) 1099511627776 := root129_rup_cert (1710930643170 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G009082F03AtanValue.lo = N3.frac (53466582599) (34359738368) := rfl
  have hBridge20 : q11EdgeS001G009082F03AtanValue.hi = N3.frac (855465321585) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1710930643168 : Int) * 34359738368 = (53466582599 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G009082F03AtanPositive.lo) = q11EdgeS001G009082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1710930643170 : Int) * 549755813888 = (855465321585 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G009082F03AtanPositive.hi) = q11EdgeS001G009082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G009082F03 : EV := ⟨⟨((2590910994529 : Rat) / 549755813888), ((5181821989065 : Rat) / 1099511627776)⟩, ⟨((3904411852081 : Rat) / 2199023255552), ((3904411852083 : Rat) / 2199023255552)⟩, ⟨((53466582599 : Rat) / 34359738368), ((855465321585 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G009082F03AtU_exact : edge q11EdgeS001G009082F03U q11EdgeS001G009082Y = q11EdgeS001G009082F03 := by
  refine q11Edge082_exact q11EdgeS001G009082F03U q11EdgeS001G009082Y q11EdgeS001G009082F03LogArgument q11EdgeS001G009082F03AtanArgument q11EdgeS001G009082F03LogValue q11EdgeS001G009082F03AtanValue q11EdgeS001G009082F03
    q11EdgeS001G009082F03LogArgument_exact q11EdgeS001G009082F03AtanArgument_exact q11EdgeS001G009082F03LogValue_exact q11EdgeS001G009082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082F03U = N3.frac (29556165545956513998021) (5007214026496063645000) := rfl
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
  have hInt18 : (0 : Int) * 5007214026496063645000 ≤ (29556165545956513998021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29556165545956513998021 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G009082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001442805299212729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001442805299212728 rfl
  have hInt22 : (0 : Int) * 1001442805299212729 ≤ (86983994330000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86983994330000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G009082F03LogValue.lo = N3.frac (3904411852081) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G009082F03LogValue.hi = N3.frac (3904411852083) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3904411852081 : Int) * (2199023255552 : Int) = (3904411852081 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F03LogValue.lo) = N3.frac (3904411852081) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3904411852083 : Int) * (2199023255552 : Int) = (3904411852083 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F03LogValue.hi) = N3.frac (3904411852083) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G009082F03AtanValue.lo = N3.frac (53466582599) (34359738368) := rfl
  have hBridge37 : q11EdgeS001G009082F03AtanValue.hi = N3.frac (855465321585) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3904411852081 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1705388596529 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F03LogValue.lo) - (1 : Rat)) = N3.frac (1705388596529) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11010980089791012263940891607040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29556165545956513998021 : Int) * (1705388596529 : Int) * (11010980089791012263940891607040000 : Int) = (50404747679197564457950375873469109 : Int) * 5007214026496063645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G009082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F03LogValue.lo) - (1 : Rat))) = N3.frac (50404747679197564457950375873469109) (11010980089791012263940891607040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (268822756098413385350119424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (86983994330000000 : Int) * (53466582599 : Int) * (268822756098413385350119424 : Int) = (36333882169030411434921875 : Int) * 1001442805299212729 * 34359738368 := rfl
  have hBridge52 : (q11EdgeS001G009082Y * q11EdgeS001G009082F03AtanValue.lo) = N3.frac (36333882169030411434921875) (268822756098413385350119424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11010980089791012263940891607040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (268822756098413385350119424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11010980089791012263940891607040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((50404747679197564457950375873469109 : Int) * 268822756098413385350119424 + (36333882169030411434921875 : Int) * 11010980089791012263940891607040000) * (11010980089791012263940891607040000 : Int) = (51892983492841050110324775873469109 : Int) * 11010980089791012263940891607040000 * 268822756098413385350119424 := rfl
  have hBridge57 : ((q11EdgeS001G009082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082F03AtanValue.lo)) = N3.frac (51892983492841050110324775873469109) (11010980089791012263940891607040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3904411852083 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1705388596531 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F03LogValue.hi) - (1 : Rat)) = N3.frac (1705388596531) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11010980089791012263940891607040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29556165545956513998021 : Int) * (1705388596531 : Int) * (11010980089791012263940891607040000 : Int) = (50404747679256676789042288901465151 : Int) * 5007214026496063645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G009082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F03LogValue.hi) - (1 : Rat))) = N3.frac (50404747679256676789042288901465151) (11010980089791012263940891607040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4301164097574614165601910784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (86983994330000000 : Int) * (855465321585 : Int) * (4301164097574614165601910784 : Int) = (581342114705166145414453125 : Int) * 1001442805299212729 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G009082Y * q11EdgeS001G009082F03AtanValue.hi) = N3.frac (581342114705166145414453125) (4301164097574614165601910784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11010980089791012263940891607040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4301164097574614165601910784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11010980089791012263940891607040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((50404747679256676789042288901465151 : Int) * 4301164097574614165601910784 + (581342114705166145414453125 : Int) * 11010980089791012263940891607040000) * (11010980089791012263940891607040000 : Int) = (51892983492901902121303288901465151 : Int) * 11010980089791012263940891607040000 * 4301164097574614165601910784 := rfl
  have hBridge77 : ((q11EdgeS001G009082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082F03AtanValue.hi)) = N3.frac (51892983492901902121303288901465151) (11010980089791012263940891607040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11010980089791012263940891607040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5181821989058 : Int) * 11010980089791012263940891607040000 ≤ (51892983492841050110324775873469109 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7862440570916067726401332874051584 rfl
  have hInt80 : (51892983492841050110324775873469109 : Int) * 1099511627776 < ((5181821989058 : Int)+1) * 11010980089791012263940891607040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3148539518874944537539558732988415 rfl
  have hBridge81 : (rdn ((q11EdgeS001G009082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082F03AtanValue.lo))) = N3.frac (5181821989058) 1099511627776 := root129_rdn_cert (5181821989058 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11010980089791012263940891607040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5181821989065 : Int)-1) * 11010980089791012263940891607040000 < (51892983492901902121303288901465151 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8704053676597876114706781937074175 rfl
  have hInt84 : (51892983492901902121303288901465151 : Int) * 1099511627776 ≤ (5181821989065 : Int) * 11010980089791012263940891607040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2306926413193136149234109669965824 rfl
  have hBridge85 : (rup ((q11EdgeS001G009082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082F03AtanValue.hi))) = N3.frac (5181821989065) 1099511627776 := root129_rup_cert (5181821989065 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G009082F03.g.lo = N3.frac (2590910994529) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5181821989058 : Int) * 549755813888 = (2590910994529 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G009082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082F03AtanValue.lo))) = q11EdgeS001G009082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G009082F03.g.hi = N3.frac (5181821989065) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5181821989065 : Int) * 1099511627776 = (5181821989065 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G009082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082F03AtanValue.hi))) = q11EdgeS001G009082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G009082F03.l.lo = N3.frac (3904411852081) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3904411852081 : Int) * 2199023255552 = (3904411852081 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F03LogValue.lo) = q11EdgeS001G009082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G009082F03.l.hi = N3.frac (3904411852083) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3904411852083 : Int) * 2199023255552 = (3904411852083 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082F03LogValue.hi) = q11EdgeS001G009082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G009082F03.a.lo = N3.frac (53466582599) (34359738368) := rfl
  have hInt107 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (53466582599 : Int) * 34359738368 = (53466582599 : Int) * 34359738368 := rfl
  have hBridge110 : q11EdgeS001G009082F03AtanValue.lo = q11EdgeS001G009082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G009082F03.a.hi = N3.frac (855465321585) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (855465321585 : Int) * 549755813888 = (855465321585 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G009082F03AtanValue.hi = q11EdgeS001G009082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G009082F03_exact : edge (q11EdgeS001G009082X + frequencyEdge 3) q11EdgeS001G009082Y = q11EdgeS001G009082F03 := by
  rw [q11EdgeS001G009082F03U_exact]
  exact q11EdgeS001G009082F03AtU_exact

end Li2Lean.P0.Q11Data
end
